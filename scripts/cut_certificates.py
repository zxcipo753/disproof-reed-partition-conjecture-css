"""Profiles, cycle packings and rational bounds for the two constructions."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

from graphs import (BAND, FIVE, classes, crossing, edges, expand, holes, members,
                    ratio, reachable, subsets, three_free, transpose)


def external(arcs, missing, counts, outside):
    forward = sum(counts[i] * outside[j] for i, j in arcs)
    h = sum(counts[i] * outside[j] + counts[j] * outside[i] for i, j in missing)
    return forward, h


def class_cuts(template, weights):
    arcs, missing = edges(template), holes(template)
    best = [None] * (len(weights) - 1)
    ratios = []
    for mask in range(1, (1 << len(weights)) - 1):
        counts = [w if mask >> i & 1 else 0 for i, w in enumerate(weights)]
        outside = [w - x for w, x in zip(weights, counts)]
        f, h = external(arcs, missing, counts, outside)
        k = mask.bit_count() - 1
        score = 2 * f - h
        best[k] = score if best[k] is None else min(best[k], score)
        ratios.append(ratio(f, h))
    return best, min(ratios)


def profile_certificate(template, weights):
    groups = classes(weights)
    n, full = sum(weights), (1 << sum(weights)) - 1
    arcs, missing = edges(template), holes(template)
    suffix = [[sum(1 << v for v in group[len(group)-s:]) for s in range(len(group)+1)]
              for group in groups]
    choices = [[comb(w, s) for s in range(w+1)] for w in weights]
    best, witnesses, covered, profiles = n*n, set(), 0, 0
    best_ratio = ratio(1, 0)
    for counts in product(*(range(w+1) for w in weights)):
        if sum(counts) in (0, n):
            continue
        outside = [w - s for w, s in zip(weights, counts)]
        f, h = external(arcs, missing, counts, outside)
        score = 2*f - h
        if score <= best:
            if score < best:
                best, witnesses = score, set()
            side = sum(table[s] for table, s in zip(suffix, counts))
            witnesses.add(min(side, full ^ side))
        best_ratio = min(best_ratio, ratio(f, h))
        covered += prod(table[s] for table, s in zip(choices, counts))
        profiles += 1
    assert covered == full - 1
    return profiles, covered // 2, best, len(witnesses), best_ratio


def direct_check(template, weights):
    rows = expand(template, weights)
    n = len(rows)
    fvalues, scores, ratios = {}, [], []
    groups = classes(weights)
    for side in range(1, (1 << n) - 1):
        f, b, h = crossing(rows, side)
        profile = tuple(sum(side >> v & 1 for v in group) for group in groups)
        fvalues[profile] = min(f, fvalues.get(profile, f))
        if side < (1 << (n-1)):
            scores.append(2*min(f, b)-h)
            ratios.append(ratio(min(f, b), h))
    for counts, smallest in fvalues.items():
        outside = [w-s for w, s in zip(weights, counts)]
        assert smallest == external(edges(template), holes(template), counts, outside)[0]
    assert profile_certificate(template, weights) == (
        len(fvalues), len(scores), min(scores), scores.count(min(scores)), min(ratios))
    assert labelled_census(rows) == (min(scores), scores.count(min(scores)), min(ratios))


def labelled_census(rows):
    """Visit each unordered proper cut once in reflected Gray order, fixing the last vertex."""
    n = len(rows)
    incoming = transpose(rows)
    neighbours = [r | s for r, s in zip(rows, incoming)]
    outdegree = [r.bit_count() for r in rows]
    indegree = [r.bit_count() for r in incoming]
    side = size = forward = backward = 0
    minimum, frequency = n*n, 0
    numerator, denominator = 1, 0
    for step in range(1, 1 << (n-1)):
        bit = step & -step
        v = bit.bit_length()-1
        inside = (neighbours[v] & side).bit_count()
        # Moving v into the set gains its outgoing exterior arcs and loses incoming interior arcs.
        if side & bit:
            size -= 1
            forward -= outdegree[v]-inside
            backward -= indegree[v]-inside
        else:
            size += 1
            forward += outdegree[v]-inside
            backward += indegree[v]-inside
        side ^= bit
        h = size*(n-size)-forward-backward
        cheap = forward if forward < backward else backward
        score = 2*cheap-h
        if score <= minimum:
            if score < minimum:
                minimum, frequency = score, 0
            frequency += 1
        if cheap*denominator < numerator*h or cheap == 0:
            numerator, denominator = cheap, h or 1
    return minimum, frequency, ratio(numerator, denominator)


def full_vertex_check():
    for template, weights, expected in (
            (FIVE, (3,3,5,5,2,3,3), (1, 8, Fraction(36, 71))),
            (BAND, (2,4,5,6,5,4,2), (1, 4, Fraction(42, 83)))):
        assert labelled_census(expand(template, weights)) == expected


def packing(template, weights, order, cycles):
    load = dict.fromkeys(edges(template), 0)
    for amount, cycle in cycles:
        assert amount > 0 and len(set(cycle)) == len(cycle)
        for arc in zip(cycle, cycle[1:] + cycle[:1]):
            load[arc] += amount
    assert sorted(order) == list(range(len(weights)))
    assert all(used <= weights[i]*weights[j] for (i, j), used in load.items())
    cost = sum(weights[i]*weights[j] for i, j in load if order.index(i) > order.index(j))
    assert cost == sum(amount for amount, _ in cycles)
    return cost


def pivots(rows, binary=False, vertices=None):
    n = len(rows)
    full = (1 << n)-1
    inc = transpose(rows)
    tried, best, margin = 0, ratio(1, 0), n*n
    if vertices is None:
        vertices = range(n)
    for z in vertices:
        out = rows[z]
        free = full ^ (out | inc[z] | (1 << z))
        if binary:
            free |= 1 << z
        for part in subsets(free):
            right = out | part
            left = inc[z] | (free ^ part)
            f = sum((rows[i] & left).bit_count() for i in members(right))
            b = sum((rows[j] & right).bit_count() for j in members(left))
            h = left.bit_count()*right.bit_count()-f-b
            if binary:
                f = min(f, b)
            else:
                h += free.bit_count()
            best = min(best, ratio(f, h))
            margin = min(margin, 2*f-h)
            tried += 1
    return tried, best, margin


def coarse_profiles():
    # The five original cliques have nonuniform interfaces at Z.
    weights = (6, 6, 5, 5, 2)
    refined = (3, 3, 5, 5, 2, 3, 3)
    rows = expand(FIVE, refined)
    la, lb, ya, yb, z, ub, ua = classes(refined)
    groups = (ua+la, ub+lb, ya, yb, z)
    constructed = [0]*24
    for group in groups:
        for i, j in combinations(group, 2):
            constructed[i] |= 1 << j
    xa, xb = groups[:2]
    for left, right in ((xa, ya), (ya, xb), (xb, yb), (yb, xa),
                        (ua, z), (ub, z), (z, la), (z, lb)):
        targets = sum(1 << j for j in right)
        for i in left:
            constructed[i] |= targets
    assert tuple(constructed) == rows
    best, opt = 24**2, ratio(1, 0)
    for counts in product(*(range(w+1) for w in weights)):
        if sum(counts) in (0, 24):
            continue
        side = sum(1 << v for group, s in zip(groups, counts) for v in group[len(group)-s:])
        f, _, h = crossing(rows, side)
        best, opt = min(best, 2*f-h), min(opt, ratio(f, h))
    assert (best, opt) == (1, Fraction(36, 71))
    return prod(w+1 for w in weights)-2


def radical():
    # In Q(sqrt(3)), represent a+b*sqrt(3) by a pair of rationals.
    def add(p, q):
        return p[0]+q[0], p[1]+q[1]

    def mul(p, q):
        a, b = p
        c, d = q
        return a*c+3*b*d, a*d+b*c

    s = (0, 1)
    r2 = (Fraction(1, 6), Fraction(1, 18))
    assert add(mul((54, 0), mul(r2, r2)), add(mul((-18, 0), r2), (1, 0))) == (0, 0)
    # At x=3r, y=sqrt(3)r, the two active identities F=rH after division by r.
    assert add((2, 0), mul(mul((6, 0), s), r2)) == (3, 1)
    assert add((4, 0), mul((9, 3), r2)) == (6, 1)
    # Set X=r*t and divide the cubic by r. Both polynomials then lie in Q(sqrt(3))[t].
    # The proposed product becomes (t-3)^2 * (leading*t + constant).
    fourth = mul(r2, r2)
    leading = mul((2, 0), fourth)
    constant = add(mul((12, 0), fourth), mul((-4, 0), r2))
    expanded = (mul((9, 0), constant),
                add(mul((9, 0), leading), mul((-6, 0), constant)),
                add(constant, mul((-6, 0), leading)), leading)
    assert expanded == ((-2, 0), add((1, 0), mul((6, 0), r2)), mul((-4, 0), r2), leading)

    low, high = Fraction(1732050, 10**6), Fraction(1732051, 10**6)
    assert low*low < 3 < high*high
    lo2, hi2 = (3+low)/18, (3+high)/18
    rl, ru = Fraction(51272, 100000), Fraction(513, 1000)
    xl, xu = Fraction(1538, 1000), Fraction(1539, 1000)
    yl, yu = Fraction(888, 1000), Fraction(889, 1000)
    assert rl*rl < lo2 < hi2 < ru*ru and 2/rl - 6*rl < 1
    assert xl*xl < 9*lo2 < 9*hi2 < xu*xu and yl*yl < 3*lo2 < 3*hi2 < yu*yu

    types = (0, 0, 1, 1, 2, 0, 0)
    terms = list(combinations_with_replacement(range(3), 2))
    active = [((0, 1, 1, 0, 0, 0), (2, 0, 0, 0, 2, 0)),
              ((0, 2, 1, 0, 0, 0), (4, 0, 0, 1, 1, 0))]

    def polynomial(pairs):
        coeff = [0]*len(terms)
        for i, j in pairs:
            coeff[terms.index(tuple(sorted((types[i], types[j]))))] += 1
        return tuple(coeff)

    def value(coeff, x, y):
        w = (1, x, y)
        return sum(c*w[i]*w[j] for c, (i, j) in zip(coeff, terms))

    counts, other, infinite = [0, 0], [], 0
    for mask in range(1, 127):
        f = polynomial((i, j) for i, j in edges(FIVE) if mask >> i & 1 and not mask >> j & 1)
        h = polynomial((i, j) for i, j in holes(FIVE) if (mask >> i ^ mask >> j) & 1)
        if (f, h) in active:
            counts[active.index((f, h))] += 1
        elif any(h):
            other.append(value(f, xl, yl)/value(h, xu, yu))
        else:
            assert value(f, xl, yl) > 0
            infinite += 1
    assert (counts, len(other), infinite) == ([4, 8], 112, 2)
    assert min(other) == Fraction(769000, 1434173) > ru
    return {"active_masks": counts, "other_finite": len(other), "zero_holes": infinite,
            "outward_bound": str(min(other))}


def verify():
    five = (3, 3, 5, 5, 2, 3, 3)
    seven = (2, 4, 5, 6, 5, 4, 2)
    report = {}
    for template, weights, expected in (
            (FIVE, five, (27646, 8388607, 1, 8, Fraction(36, 71))),
            (BAND, seven, (56698, 134217727, 1, 4, Fraction(42, 83)))):
        rows = expand(template, weights)
        assert three_free(rows) and reachable(rows) and reachable(transpose(rows))
        arc_count = sum(r.bit_count() for r in rows)
        assert (arc_count, len(holes(rows))) == ((195, 81) if template == FIVE else (285, 93))
        prof = profile_certificate(template, weights)
        assert prof == expected
        floors, best = class_cuts(template, weights)
        assert best == prof[-1]
        assert floors == ([4, 4, 1, 1, 4, 4] if template == FIVE else [6, 1, 3, 3, 1, 6])
        report[str(len(rows))] = dict(profiles=prof[0], bipartitions=prof[1], minimum=prof[2],
                                      attainments=prof[3], ratio=str(best), arcs=arc_count,
                                      missing=len(holes(rows)), class_minima=floors)
        direct_check(template, (2, 1, 2, 1, 1, 1, 2))
    for group in ((1, 0, 5, 4), (3, 2, 6)):
        assert all(BAND[i] >> j & 1 for k, i in enumerate(group) for j in group[k+1:])
    rows = expand(BAND, seven)
    by_class = [pivots(rows, vertices=group) for group in classes(seven)]
    assert [c for c, _, _ in by_class] == [64, 256, 640, 1536, 640, 256, 64]
    assert [m for _, _, m in by_class] == [1, 1, 1, 3, 1, 1, 1]
    assert [str(q) for _, q, _ in by_class] == ["30/59", "42/83", "42/83", "16/31",
                                                 "42/83", "42/83", "30/59"]
    report["28"]["locked_assignments"] = sum(c for c, _, _ in by_class)
    assert report["28"]["locked_assignments"] == 3456
    report["28"]["locked_ratio"] = str(min(q for _, q, _ in by_class))
    report["28"]["pivot_classes"] = [[c, str(q), m] for c, q, m in by_class]
    report["24"]["coarse_profiles"] = coarse_profiles()
    report["24"]["feedback"] = packing(FIVE, five, (5, 3, 6, 4, 0, 2, 1),
        [(9, (0, 2, 5, 3)), (6, (0, 2, 5, 4)), (15, (1, 3, 6, 2))])
    report["28"]["feedback"] = packing(BAND, seven, (0, 3, 2, 1, 6, 5, 4),
        [(8, (0, 3, 2, 1)), (10, (1, 4, 3, 2)), (2, (1, 5, 4, 3, 2)),
         (10, (2, 5, 4, 3)), (8, (3, 6, 5, 4))])
    assert (report["24"]["feedback"], report["28"]["feedback"]) == (30, 38)
    for a in range(3, 51):
        b, c = 2*a-1, 2
        w = (a, a, b, b, c, a, a)
        assert sum(w) == 8*a and min(class_cuts(FIVE, w)[0]) == 1
        assert sum(w[i]*w[j] for i, j in holes(FIVE)) == 8*a*a+4*a-3
        assert 2*a*b == 4*a*a-2*a
        for s in range(2*a+1):
            assert a*min(s, 2*a-s) <= s*(2*a-s)
    for template, n, w, opt in (
            (FIVE, 493, (62, 62, 95, 95, 55, 62, 62), Fraction(7595, 14813)),
            (BAND, 5160, (366, 715, 951, 1096, 951, 715, 366), Fraction(1443432, 2819747))):
        assert sum(w) == n and class_cuts(template, w)[1] == opt
        report[str(sum(w))] = {"ratio": str(opt)}
    report["algebraic_bound"] = radical()
    mu = Fraction(16065, 100000)
    assert 4*mu**2+5*mu-1 <= 0 and 24*mu**4+49*mu**3+8*mu**2-19*mu+2 <= 0
    assert 8*mu**3+20*mu**2+13*mu-5 <= 0 and 32*mu**4-8*mu**3-159*mu**2-130*mu+25 >= 0
    assert 1/(1+mu) == Fraction(20000, 23213)
    report["universal_upper_bound"] = str(1/(1+mu))
    return report
