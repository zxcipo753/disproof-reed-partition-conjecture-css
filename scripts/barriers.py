"""Direct cut counts for weighted pivots, local changes and insertion orders."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

from graphs import BAND, CYCLE, FIVE, classes, crossing, expand, members, three_free, transpose


def two_pivots(sign, rows, cols):
    a, b = sum(rows), sum(cols)
    f = [sum(w*s for w, s in zip(cols, row)) for row in sign]
    g = [sum(w*row[j] for w, row in zip(rows, sign)) for j in range(len(cols))]
    total = 0
    for i, j in product(range(len(rows)), range(len(cols))):
        chosen_row = [row[j] == 1 for row in sign]
        chosen_col = [s == -1 for s in sign[i]]
        assert chosen_row[i] != chosen_col[j]
        x = sum(w for w, take in zip(rows, chosen_row) if take)
        y = sum(w for w, take in zip(cols, chosen_col) if take)
        backward = sum(rows[u]*cols[v] for u in range(len(rows)) for v in range(len(cols))
                       if (not chosen_row[u] and chosen_col[v] and sign[u][v] == 1)
                       or (chosen_row[u] and not chosen_col[v] and sign[u][v] == -1))
        q = 2*backward - x*(a-x) - y*(b-y)
        U = sum(w*val*row[j] for w, val, row in zip(rows, f, sign))
        V = sum(w*val*s for w, val, s in zip(cols, g, sign[i]))
        assert 4*q == (g[j]+f[i])**2-(a-b)**2-2*(U+V)
        total += rows[i]*cols[j]*q
    imbalance = sum(w*x for w, x in zip(rows, f))
    square_r = sum(w*x*x for w, x in zip(rows, f))
    square_c = sum(w*x*x for w, x in zip(cols, g))
    assert 4*total == (b-2*a)*square_r+(a-2*b)*square_c+2*imbalance**2-a*b*(a-b)**2
    assert total <= 0


def weighted_checks(rng):
    checksum = 0
    for _ in range(160):
        n, m = rng.randint(2, 8), rng.randint(2, 8)
        sign = [rng.choices((-1, 1), k=m) for _ in range(n)]
        rows = [rng.randint(1, 20) for _ in range(n)]
        cols = [rng.randint(1, 20) for _ in range(m)]
        two_pivots(sign, rows, cols)
        checksum += sum(rows)*sum(cols)
    return dict(samples=160, sum_of_interface_sizes=checksum)


def odd_cycles():
    pairs = tuple(combinations(range(6), 2))
    weights = (1, 2, 13, 4, 8, 3)
    count = 0
    for mask in range(1 << len(pairs)):
        nbr = [0]*6
        for k in members(mask):
            i, j = pairs[k]
            nbr[i] |= 1 << j
            nbr[j] |= 1 << i
        if any(nbr[i] & nbr[j] for i, j in pairs if nbr[i] >> j & 1):
            continue
        for v in range(6):
            cycle = 63 ^ (1 << v)
            if all((nbr[i] & cycle).bit_count() == 2 for i in members(cycle)):
                assert all((r & cycle).bit_count() <= 2 for r in nbr)
                assert any(2*sum(weights[j] for j in members(nbr[i])) <= sum(weights)-weights[i]
                           for i in members(cycle))
                count += 1
    assert count == 792
    return count


def local_moves(w):
    size, n = 2*w+1, 4*(2*w+1)
    groups = classes((size,)*4)
    masks = [sum(1 << v for v in group) for group in groups]
    rows = [0]*n
    for i, group in enumerate(groups):
        for cycle in (group[:w], group[w:]):
            for u, v in zip(cycle, cycle[1:]+cycle[:1]):
                rows[u] = masks[(i+1) % 4] | (1 << v)
    inc = transpose(rows)
    assert three_free(rows) and all(r.bit_count() == s.bit_count() for r, s in zip(rows, inc))
    chosen = sum(1 << v for v in groups[0][w:]+groups[1][:w])

    def score(mask):
        f, b, h = crossing(rows, mask)
        return 2*min(f, b)-h

    assert score(chosen) == 1 and score(masks[0] | masks[1]) == 0
    moves = {1 << i for i in range(n)}
    moves.update((1 << i) | (1 << j) for i, j in combinations(range(n), 2))
    for i in range(n):
        for hood in (rows[i], inc[i], rows[i] | (1 << i), inc[i] | (1 << i)):
            moves.update((hood, hood & chosen, hood & ~chosen))
    resulting = {chosen ^ move for move in moves if move} - {0, (1 << n)-1}
    assert all(score(mask) >= 1 for mask in resulting)
    return len(resulting)


def signed_pair(i, j, cutoff=0):
    value = (1, 1, 0, -1)[(j-i) % 4]
    return 0 if value < 0 and j-i <= cutoff else value


def order_cost(order, cutoff=0):
    return sum(signed_pair(i, j, cutoff) < 0 if i < j else signed_pair(j, i, cutoff) > 0
               for i, j in combinations(order, 2))


def cross(left, right):
    return sum(signed_pair(i, j) for i in left for j in right)


def end_cost(outdegree, indegree):
    d = outdegree+indegree
    cost = Fraction()
    for earlier in range(d+1):
        count = sum(min(j, earlier-j)*comb(outdegree, j)*comb(indegree, earlier-j)
                    for j in range(max(0, earlier-indegree), min(earlier, outdegree)+1))
        cost += Fraction(count, (d+1)*comb(d, earlier))
    return cost


def insertion():
    orders = {()}
    prefix = (0, 4, 1, 5, 2, 7, 6, 10, 14, 3)
    for vertex in prefix:
        following = set()
        for order in orders:
            candidates = [order[:j]+(vertex,)+order[j:] for j in range(len(order)+1)]
            costs = [order_cost(candidate) for candidate in candidates]
            following.update(s for s, c in zip(candidates, costs) if c == min(costs))
        orders = following
    assert orders == {(7, 0, 4, 1, 5, 2, 6, 10, 14, 3)}
    used = set()
    for i, j in product(range(4), repeat=2):
        cycle = (4*i, 4*j+1, 4*i+2, 4*j+3)
        for arc in zip(cycle, cycle[1:]+cycle[:1]):
            assert arc not in used and order_cost(arc) == 0
            used.add(arc)
    assert (3, 7) not in used and order_cost((7, 3)) == 1
    costs = {}
    for t in (2, 4, 8, 16):
        expectation = 4*sum(end_cost(t+j, 2*t-1-j) for j in range(t))
        costs[t] = str(expectation/(2*t*t))
    assert costs[2] == "17/20"
    return costs


def order_moves():
    table = [[cross(range(a), range(a, a+b)) for b in range(4)] for a in range(4)]
    assert table == [[0,0,0,0], [0,1,1,0], [0,1,0,0], [0,0,0,1]]
    # Removing a consecutive group of four from a block preserves all other residues.
    # It subtracts a nonnegative amount from the change of every three-block permutation.
    for a, b, c in product(range(4), repeat=3):
        blocks = (tuple(range(a)), tuple(range(a, a+b)), tuple(range(a+b, a+b+c)))
        before = order_cost(sum(blocks, ()))
        assert all(order_cost(sum(perm, ())) >= before for perm in permutations(blocks))
    assert order_cost((2, 3, 0, 4, 1)) == order_cost(tuple(range(5)))-1
    for t in (2, 3, 4, 7):
        order = tuple(range(4*t))
        old = order_cost(order)
        assert old == 2*t*t-t and order_cost(sorted(order, key=lambda v: v % 4)) == t*t
        for a, b in combinations(range(4*t+1), 2):
            assert order_cost(order[:a]+order[a:b][::-1]+order[b:]) >= old
    # Exhaust all permutations of up to four consecutive blocks on small examples.
    for t, cutoff in ((2, 3), (3, 8), (4, 12)):
        order = tuple(range(4*t))
        removed = sum(4*t-d for d in range(3, min(cutoff, 4*t-1)+1, 4))
        assert order_cost(order, cutoff) == 2*t*t-t-removed
        for k in (2, 3, 4):
            for ends in combinations(range(4*t+1), k+1):
                blocks = [order[a:b] for a, b in zip(ends, ends[1:])]
                # Only inverted pairs change the cost. Measure the signed sum in the actual graph.
                delta = {(i,j): sum(signed_pair(u,v,cutoff) for u in blocks[i] for v in blocks[j])
                         for i,j in combinations(range(k), 2)}
                for perm in permutations(range(k)):
                    assert sum(d for (i,j), d in delta.items() if perm.index(i)>perm.index(j)) >= 0
    for k in (2, 3, 7, 13, 21):
        pairs = comb(k, 2)
        bound = 36*pairs+4
        cap = k*bound
        t = 100*cap
        removed = sum(4*t-d for d in range(3, cap+1, 4))
        assert bound//4 > 9*pairs and Fraction(2*t*t-t-removed, 2*t*t+removed) > Fraction(98, 100)


def field_checks():
    """Compute signed variation by pairs and independently by summing threshold cuts."""
    examples = (
        (CYCLE, 0, ("2", "2", "3/2", "1", "1")),
        (expand(CYCLE, (4,)*4, internal="cycle"), 0, ("26", "26", "179/8", "37", "69")),
        (expand(FIVE, (3,3,5,5,2,3,3)), 1, ("81/2", "8312/195", "2525/72", "259/3", "1693/12")),
        (expand(BAND, (2,4,5,6,5,4,2)), 1, ("42", "838/19", "3767/98", "445/4", "5003/28")),
    )
    report = {}
    for rows, floor, expected in examples:
        n, inc = len(rows), transpose(rows)
        divergence = [r.bit_count()-s.bit_count() for r, s in zip(rows, inc)]
        pairs = [(i, j, 1 if (rows[i] | inc[i]) >> j & 1 else -1)
                 for i, j in combinations(range(n), 2)]
        cut_cache = {}

        def variation(vector):
            phi = sum(w*abs(vector[i]-vector[j]) for i, j, w in pairs)
            phi -= abs(sum(d*x for d, x in zip(divergence, vector)))
            levels = sorted(set(vector))
            f = b = h = pointwise = 0
            for a, z in zip(levels, levels[1:]):
                mask = sum(1 << i for i, value in enumerate(vector) if value > a)
                if mask not in cut_cache:
                    cut_cache[mask] = crossing(rows, mask)
                forward, backward, missing = cut_cache[mask]
                f += (z-a)*forward
                b += (z-a)*backward
                h += (z-a)*missing
                pointwise += (z-a)*(2*min(forward, backward)-missing)
            assert phi == 2*min(f,b)-h and phi >= pointwise >= floor*(levels[-1]-levels[0])
            return phi

        all_pairs = [[variation([((rows[v] >> j) & 1)-((inc[u] >> j) & 1) for j in range(n)])
                      for v in range(n)] for u in range(n)]
        arc_values = [all_pairs[u][v] for u, row in enumerate(rows) for v in members(row)]
        values = [[all_pairs[v][v] for v in range(n)], arc_values,
                  [x for row in all_pairs for x in row]]
        for target in (inc, rows):
            values.append([variation([(r & x).bit_count() for x in target]) for r in rows])
        means = [str(Fraction(sum(v), len(v))) for v in values]
        assert means == list(expected)
        report[str(n)] = means
    return report


def verify():
    for signs in product((-1, 1), repeat=9):
        matrix = [signs[i:i+3] for i in (0, 3, 6)]
        for a, b in (((1,1,1),(1,1,1)), ((2,3,8),(7,3,3)),
                     ((1,1,2),(17,2,5)), ((16,3,2),(1,2,1))):
            two_pivots(matrix, a, b)
    # A triangle-free substitution cannot complete the seven-vertex prime example.
    n = 7
    rows = [sum(1 << ((i+s) % n) for s in (1, 2)) for i in range(n)]
    incoming = transpose(rows)
    assert three_free(rows)
    for i, j in combinations(range(n), 2):
        if not (rows[i] | incoming[i]) >> j & 1:
            assert rows[i] & incoming[j] and rows[j] & incoming[i]
    for mask in range(1, 127):
        if mask.bit_count() > 1:
            assert any((r & mask) not in (0, mask) for v in members(127 ^ mask)
                       for r in (rows[v], incoming[v]))
    f, b, h = crossing(rows, 7)
    assert 2*min(f,b) == h
    order = (2, 1, 3, 0)
    tournament = [sum(1 << j for j in order[order.index(i)+1:]) for i in range(4)]
    scores = []
    for i, j in product(range(2), (2, 3)):
        side = sum(1 << v for v in range(4) if tournament[v] >> (j if v < 2 else i) & 1)
        _, backward, h = crossing(tournament, side)
        scores.append(2*backward-h)
    assert scores == [2, 0, 0, 0]
    vector = (3, -1, -1, -1, 1, 1, 1, -3)
    assert sum(vector[:4]) == sum(vector[4:]) == 0
    right = sum(x > 0 for x in vector[4:])
    left = sum(x > 0 for x in vector[:4])
    assert (left-right)**2 == 4
    assert local_moves(4) == 888
    order_moves()
    return dict(two_pivot_matrices_with_weights=2048, marked_odd_cycles=odd_cycles(),
                local_moves=888, rounded_score=4, augmented_pivot_scores=scores,
                end_insertion_ratios=insertion(), cheapest_slot_forced_lower_bound=17,
                field_means=field_checks())
