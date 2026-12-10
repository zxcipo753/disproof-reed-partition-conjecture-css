"""Integer Laplacian tests and directed triple identities."""

from fractions import Fraction
from itertools import combinations

from cut_certificates import pivots
from graphs import (CYCLE, FIVE, band, classes, crossing, expand, members,
                    reachable, three_free, transpose)


def laplacian(rows):
    inc = transpose(rows)
    graph = [r | s for r, s in zip(rows, inc)]
    return [[row.bit_count() if i == j else -((row >> j) & 1) for j in range(len(rows))]
            for i, row in enumerate(graph)]


def positive(matrix, strict=False):
    """Fraction-free symmetric elimination. A zero diagonal in a PSD matrix has a zero row."""
    m = [list(row) for row in matrix]
    previous = 1
    for i in range(len(m)):
        pivot = m[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if strict or any(m[i][i+1:]):
                return False
            continue
        for j in range(i+1, len(m)):
            for k in range(j, len(m)):
                value = pivot*m[j][k]-m[i][j]*m[i][k]
                m[j][k] = value // previous
                assert m[j][k]*previous == value
        previous = pivot
    return True


def gap_test(lap, value, strict=False):
    # L+J moves the constant eigenvector to eigenvalue n, leaving its complement unchanged.
    return positive([[x+1-(value if i == j else 0) for j, x in enumerate(row)]
                     for i, row in enumerate(lap)], strict)


def triple_identity(rows):
    n, m = len(rows), sum(r.bit_count() for r in rows)
    incoming = transpose(rows)
    orientation = [[((rows[i] >> j) & 1)-((incoming[i] >> j) & 1) for j in range(n)]
                   for i in range(n)]
    assert three_free(rows) and all(sum(row) == 0 for row in orientation)
    t1 = t3 = paths = curl = 0
    for i, j, k in combinations(range(n), 3):
        a, b, c = orientation[i][j], orientation[j][k], orientation[k][i]
        count = abs(a)+abs(b)+abs(c)
        t1 += count == 1
        t3 += count == 3
        paths += count == 2 and abs(a+b+c) == 2
        curl += (a+b+c)**2
    energy = sum((row[i]-row[j])**2 for i, j in combinations(range(n), 2)
                 if orientation[i][j] == 0 for row in orientation)
    assert curl == n*m == t1+4*paths+t3 and energy == n*m+t1-t3
    assert sum(x*x for row in orientation for x in row) == 2*m
    return t1, t3


def verify():
    report = {}
    for a, b in ((4, 4), (5, 8), (9, 6)):
        w = (a, b, a, b)
        rows = expand(CYCLE, w, internal="cycle")
        p, q = 2*a, 2*b
        inc = transpose(rows)
        assert all(r.bit_count() == s.bit_count() for r, s in zip(rows, inc))
        groups = classes(w)
        xmask = sum(1 << v for v in groups[0]+groups[2])
        ymask = sum(1 << v for v in groups[1]+groups[3])
        for x in members(xmask):
            for y in members(ymask):
                side = (rows[x] & ymask) | (rows[y] & xmask)
                f, back, h = crossing(rows, side)
                assert 2*side.bit_count() == p+q and f == back
                assert 4*(2*f-h) == -(p-q)**2
        lap = laplacian(rows)
        assert gap_test(lap, min(p, q)) and not gap_test(lap, min(p, q), strict=True)
        t1, t3 = triple_identity(rows)
        report[f"{a},{b}"] = dict(join_sides=[p, q], gap=min(p, q), score=-(p-q)**2//4,
                                   t1=t1, t3=t3)
        if a == b == 4:
            count, best, _ = pivots(rows, binary=True)
            assert best == Fraction(17, 29) and (t1, t3) == (64, 128)
            report["4,4"].update(locked_ratio=str(best), locked_binary_assignments=count)
    for n in (7, 9, 16, 32):
        rows = band(n)
        assert three_free(rows) and reachable(rows) and reachable(transpose(rows))
        lap = laplacian(rows)
        assert gap_test(lap, n-4, strict=True)
        if n == 7:
            assert positive([[2*(x+1)-7*(i == j) for j, x in enumerate(row)]
                             for i, row in enumerate(lap)], strict=True)

    rows = expand(FIVE, (3, 3, 5, 5, 2, 3, 3))
    lap = laplacian(rows)
    assert gap_test(lap, 12) and not gap_test(lap, 12, strict=True)
    la, lb, ya, yb, z, ub, ua = classes((3, 3, 5, 5, 2, 3, 3))
    groups = (ua+la, ub+lb, ya, yb, z)
    sign = [1 if v in groups[0]+groups[1] else -1 for v in range(24)]
    # Compare every entry of the two quadratic forms.
    for i in range(24):
        for j in range(24):
            internal = next((g for g in groups if i in g and j in g), ())
            local = (len(internal)-1 if i == j else -1) if internal else 0
            assert 2*lap[i][j]-24*(i == j)+1 == sign[i]*sign[j]+2*local
    report["five_clique_gap"] = 12
    return report
