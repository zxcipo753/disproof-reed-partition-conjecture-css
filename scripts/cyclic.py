"""Exact cyclic cut witnesses from intervals in a group and its quotients."""

from collections import Counter
from functools import lru_cache
from math import gcd

from graphs import members


def step_supports(n):
    half, full = (n-1)//2, (1 << n)-1
    choices = [[] for _ in range(half+1)]
    for i in range(1, half+1):
        for x in (i, n-i):
            if 3*x % n:
                choices[i].append((1 << x, 1 << (n-x), 1 << ((-2*x) % n), x))
    # Each call records the current set, then appends a larger unsigned step.
    # forbidden contains -(A+A); opposite also keeps -A as a cyclic bit vector.
    total, dense = 0, Counter()

    def visit(start, chosen, opposite, forbidden, support, size):
        nonlocal total
        total += 1
        if 4*size > n-1:
            dense[support] += 1
        for i in range(start, half+1):
            for bit, neg, double, x in choices[i]:
                if bit & forbidden or double & chosen:
                    continue
                shifted = ((opposite << (n-x)) | (opposite >> x)) & full
                visit(i+1, chosen | bit, opposite | neg, forbidden | shifted | double,
                      support | (1 << (i-1)), size+1)

    visit(1, 0, 0, 0, 0, 0)
    return total, dense


@lru_cache(maxsize=64)
def distance_tables(d):
    return [(u, tuple(min((u*s) % d, (-u*s) % d) for s in range(d)))
            for u in range(1, d//2+1) if gcd(u, d) == 1]


def interval(n, steps, d):
    mult = n//d
    for u, table in distance_tables(d):
        histogram = [0]*(d//2+1)
        for s in steps:
            histogram[table[s % d]] += 1
        moving = len(steps)-histogram[0]
        f = 0
        for k in range(1, d//2+1):
            f += moving
            if 4*f <= mult*k*(d-k):
                return d, u, k
            moving -= histogram[k]
    return None


def recount(n, steps, witness):
    d, u, k = witness
    side = sum(1 << i for i in range(n) if u*i % d < k)
    full = (1 << n)-1
    f = 0
    for s in steps:
        translated = ((side << s) | (side >> (n-s))) & full
        f += (translated & ~side).bit_count()
    assert 0 < side < full and 4*f <= side.bit_count()*(n-side.bit_count())


def exhaustive():
    total = dense = supports = quotient = 0
    by_order = {}
    for n in range(2, 36):
        count, frequencies = step_supports(n)
        if n <= 12:
            # Directly try all subsets of the nonzero residues without the search recurrence.
            direct, direct_dense = 0, Counter()
            for mask in range(1 << (n-1)):
                selected = {v+1 for v in members(mask)}
                if any(n-x in selected for x in selected):
                    continue
                if any((-x-y) % n in selected for x in selected for y in selected):
                    continue
                direct += 1
                if 4*len(selected) > n-1:
                    unsigned = sum(1 << (min(x, n-x)-1) for x in selected)
                    direct_dense[unsigned] += 1
            assert direct == count and direct_dense == frequencies
        total += count
        if n == 23:
            assert total == 14300
        dense += sum(frequencies.values())
        supports += len(frequencies)
        divisors = [d for d in range(2, n) if n % d == 0]
        local_quotients = 0
        for mask in frequencies:
            steps = tuple(i+1 for i in members(mask))
            witness = interval(n, steps, n)
            if witness is None:
                for d in divisors:
                    witness = interval(n, steps, d)
                    if witness is not None:
                        break
                local_quotients += 1
            assert witness is not None
            recount(n, steps, witness)
        quotient += local_quotients
        by_order[n] = [count, sum(frequencies.values()), len(frequencies), local_quotients]
    assert (total, dense, supports, quotient) == (932570, 27994, 10516, 245)
    return dict(step_sets=total, dense_presentations=dense, dense_supports=supports,
                proper_quotients=quotient, failures=0, by_order=by_order)


def sample(rng):
    orders = (83, 89, 97, 101, 107, 113, 121, 127, 149, 163, 181, 191, 211, 223, 241, 257)
    summaries = {}
    for n in orders:
        seen, dense = set(), 0
        for trial in range(64):
            candidates = list(range(1, n))
            rng.shuffle(candidates)
            if trial % 2:
                unit = rng.choice(distance_tables(n))[0]
                interval_seed = [unit*i % n for i in range(1, (n-1)//3+1)]
                candidates = rng.sample(interval_seed, len(interval_seed)-rng.randrange(1, 9)) + candidates
            chosen, neg, forbidden = 0, 0, 0
            full = (1 << n)-1
            for x in candidates:
                bit = 1 << x
                double = 1 << ((-2*x) % n)
                if (chosen | neg | forbidden) & bit or double & chosen or not (3*x % n) or 2*x == n:
                    continue
                forbidden |= (((neg << (n-x)) | (neg >> x)) & full) | double
                neg |= 1 << (n-x)
                chosen |= bit
            if chosen in seen:
                continue
            seen.add(chosen)
            steps = tuple(members(chosen))
            assert not chosen & neg and all(not (chosen >> ((-i-j) % n)) & 1
                                             for i in steps for j in steps)
            witness = interval(n, steps, n)
            if witness is None:
                witness = next((w for d in range(2, n) if n % d == 0
                                for w in [interval(n, steps, d)] if w), None)
            assert witness is not None
            recount(n, steps, witness)
            dense += 4*len(steps) > n-1
        summaries[n] = {"distinct": len(seen), "dense": dense}
    return summaries
