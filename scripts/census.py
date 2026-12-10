"""Isomorph-free output by vertex extension and canonical labelling, through order six."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product

from graphs import members, ratio, subsets, transpose
from spectral import gap_test, laplacian, triple_identity


@lru_cache(maxsize=1024)
def relabelling(order):
    old_to_new = {u: 1 << j for j, u in enumerate(order)}
    return tuple(sum(old_to_new[v] for v in members(mask)) for mask in range(1 << len(order)))


def canonical(rows):
    incoming = transpose(rows)
    cells = [tuple(range(len(rows)))]
    while True:
        masks = [sum(1 << v for v in cell) for cell in cells]
        refined = []
        for cell in cells:
            buckets = defaultdict(list)
            for v in cell:
                key = tuple(((rows[v] & mask).bit_count(), (incoming[v] & mask).bit_count())
                            for mask in masks)
                buckets[key].append(v)
            refined.extend(tuple(buckets[k]) for k in sorted(buckets))
        if len(refined) == len(cells):
            break
        cells = refined
    orders = []
    for cell in cells:
        if all((rows[v], incoming[v]) == (rows[cell[0]], incoming[cell[0]]) for v in cell):
            orders.append((cell,))
        else:
            orders.append(permutations(cell))
    candidates = []
    for parts in product(*orders):
        order = sum(parts, ())
        table = relabelling(order)
        candidates.append(tuple(table[rows[v]] for v in order))
    return min(candidates)


def types():
    level = {(0,)}
    for n, expected in enumerate((2, 6, 32, 317, 6583), start=1):
        following = set()
        for rows in level:
            for out in range(1 << n):
                forbidden = out
                for v in members(out):
                    forbidden |= rows[v]
                for inc in subsets(((1 << n)-1) ^ forbidden):
                    extension = tuple(row | (((inc >> v) & 1) << n) for v, row in enumerate(rows))
                    following.add(canonical(extension+(out,)))
        assert len(following) == expected
        level = following
    return sorted(level)


TARGETS = tuple(Fraction(x) for x in ("1/2", "3/5", "13/20", "2/3", "3/4", "1077/1250"))
VERTICES = tuple(range(6))
PROPER = range(1, 63)
BITS = [1 << v for v in VERTICES]


def tables(rows, inc):
    f = [0]*64
    for side in range(1, 64):
        bit = side & -side
        v, rest = bit.bit_length()-1, side ^ bit
        f[side] = f[rest]+rows[v].bit_count()-((rows[v] | inc[v]) & rest).bit_count()
    h = [s.bit_count()*(6-s.bit_count())-f[s]-f[63 ^ s] for s in range(64)]
    cheap = [min(f[s], f[63 ^ s]) for s in range(64)]
    return f, h, cheap


def field_integral(values, f, h):
    levels = sorted(set(values))
    plus = minus = missing = 0
    masks = []
    for a, b in zip(levels, levels[1:]):
        side = sum(bit for bit, val in zip(BITS, values) if val > a)
        masks.append(side)
        plus += (b-a)*f[side]
        minus += (b-a)*f[63 ^ side]
        missing += (b-a)*h[side]
    return masks, min(plus, minus), missing


def graph_statistics(rows, inc, f, h, cheap):
    cut_ratio = [ratio(c, holes) for c, holes in zip(cheap, h)]
    directed = [ratio(c, holes) for c, holes in zip(f, h)]
    result = {}

    def best(name, masks):
        options = [cut_ratio[s] for s in masks if 0 < s < 63]
        if options:
            result[name] = min(options)

    arcs = [(v, u) for v, row in enumerate(rows) for u in members(row)]
    best("all cuts", PROPER)
    best("singleton", BITS)
    for name, nbr in (("out", rows), ("in", inc)):
        best("open "+name, nbr)
        best("closed "+name, (r | bit for r, bit in zip(nbr, BITS)))
    best("arc endpoints", (BITS[v] | BITS[u] for v, u in arcs))
    for name, pairs in (("vertex", zip(VERTICES, VERTICES)), ("arc", arcs),
                        ("ordered pair", product(VERTICES, repeat=2))):
        masks, num, den = [], 0, 0
        for u, v in pairs:
            pos, neg = rows[v] & ~inc[u], inc[u] & ~rows[v]
            if pos or neg:
                masks.extend((pos, 63 ^ neg))
                num += min(f[pos]+f[63 ^ neg], f[63 ^ pos]+f[neg])
                den += h[pos]+h[neg]
        if masks:
            best(name+" thresholds", masks)
            result[name+" mean"] = ratio(num, den)

    all_locked, pull, second = [], [], []
    coin_n, coin_d = Fraction(), Fraction()
    for i, (row, incoming) in enumerate(zip(rows, inc)):
        free = 63 ^ (row | incoming)
        opts = [row | m for m in subsets(free) if 0 < (row | m) < 63]
        all_locked.extend(opts)
        coin_n += Fraction(sum(cheap[s] for s in opts), len(opts))
        coin_d += Fraction(sum(h[s] for s in opts), len(opts))
        forced, ties = row, 0
        for v in members(free ^ BITS[i]):
            left = (row & inc[v]).bit_count()
            right = (incoming & rows[v]).bit_count()
            if right < left:
                forced |= BITS[v]
            elif right == left:
                ties |= BITS[v]
        pull.extend((forced, forced | BITS[i], forced | ties, forced | ties | BITS[i]))
        second.extend(row | (s & ~incoming) for s in rows)
    best("locked", all_locked)
    best("locked pull", pull)
    best("locked second pivot", second)
    result["directed locked"] = min(directed[s] for s in all_locked)
    result["fair locked mean"] = ratio(coin_n, coin_d)

    divergence = [[r.bit_count()-s.bit_count() for r, s in zip(rows, inc)]]
    for name, vectors in (("two-step", [[(r & c).bit_count() for c in inc] for r in rows]),
                          ("out-overlap", [[(r & c).bit_count() for c in rows] for r in rows]),
                          ("divergence", divergence)):
        masks, num, den = [], 0, 0
        for vector in vectors:
            cuts, p, q = field_integral(vector, f, h)
            masks.extend(cuts)
            num += p
            den += q
        if masks:
            best(name+" thresholds", masks)
            result[name+" mean"] = ratio(num, den)
    return result


def verify():
    maxima, eligible, failures = {}, defaultdict(int), defaultdict(lambda: [0]*len(TARGETS))
    above = strong = euler = 0
    strong_equal = euler_equal = False
    for rows in types():
        inc = transpose(rows)
        f, h, cheap = tables(rows, inc)
        for name, value in graph_statistics(rows, inc, f, h, cheap).items():
            eligible[name] += 1
            maxima[name] = max(value, maxima.get(name, value))
            for k in range(bisect_left(TARGETS, value)):
                failures[name][k] += 1
        lap = laplacian(rows)
        high = gap_test(lap, 3, strict=True)
        above += high
        if min(f[1:63]) > 0:
            strong += 1
            assert not high
            strong_equal |= gap_test(lap, 3)
        if all(r.bit_count() == c.bit_count() for r, c in zip(rows, inc)):
            euler += 1
            triple_identity(rows)
            assert not gap_test(lap, 2, strict=True)
            euler_equal |= gap_test(lap, 2)
    assert (above, strong, euler) == (82, 75, 5) and strong_equal and euler_equal
    result = {k: {"eligible": eligible[k], "max": str(v), "failures": failures[k]}
              for k, v in sorted(maxima.items())}
    # Entries give eligibility, the exact maximum, and strict failure counts at TARGETS.
    perfect = (6583, "1/2", (0,0,0,0,0,0))
    proper = (6582, "1/2", (0,0,0,0,0,0))
    expected = {
        "all cuts": perfect, "singleton": perfect, "closed out": perfect, "closed in": perfect,
        "locked": perfect, "locked pull": perfect, "directed locked": perfect,
        "vertex thresholds": proper, "ordered pair thresholds": proper,
        "locked second pivot": proper, "out-overlap thresholds": proper,
        "open out": (6582, "1", (2,2,2,1,1,1)),
        "open in": (6582, "1", (2,2,2,1,1,1)),
        "arc endpoints": (6582, "1", (4,4,4,2,2,2)),
        "arc thresholds": (6527, "1", (3,3,3,3,3,3)),
        "two-step thresholds": (6527, "1", (3,3,3,2,2,2)),
        "vertex mean": (6582, "1", (1722,1020,844,636,362,198)),
        "arc mean": (6527, "1", (312,135,81,61,33,7)),
        "ordered pair mean": (6582, "1", (919,395,260,214,83,14)),
        "two-step mean": (6527, "1", (138,68,47,35,16,10)),
        "out-overlap mean": (6582, "4", (1431,914,706,617,401,255)),
        "divergence thresholds": (6578, "inf", (7,7,7,7,7,7)),
        "divergence mean": (6578, "inf", (15,15,15,11,11,11)),
        "fair locked mean": (6583, "14/19", (166,30,19,11,0,0)),
    }
    assert set(result) == set(expected)
    for name, (count, maximum, failures_expected) in expected.items():
        assert eligible[name] == count and str(maxima[name]) == maximum
        assert tuple(failures[name]) == failures_expected
    return dict(types=6583, thresholds=[str(x) for x in TARGETS], statistics=result,
                spectral_above_half=above, strong_types=strong, eulerian_types=euler,
                strong_maximum_gap=3, eulerian_maximum_gap=2)
