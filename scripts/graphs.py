"""Small oriented graphs, represented by one outgoing-neighbour bit mask per vertex."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import inf


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part - 1) & mask


def transpose(rows):
    incoming = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in members(row):
            incoming[j] |= 1 << i
    return tuple(incoming)


def three_free(rows):
    incoming = transpose(rows)
    for u, row in enumerate(rows):
        if row & ((1 << u) | incoming[u]):
            return False
        if any(rows[v] & incoming[u] for v in members(row)):
            return False
    return True


def reachable(rows):
    seen = frontier = 1
    while frontier:
        reached = 0
        for v in members(frontier):
            reached |= rows[v]
        frontier = reached & ~seen
        seen |= reached
    return seen == (1 << len(rows)) - 1


def edges(rows):
    return [(i, j) for i, row in enumerate(rows) for j in members(row)]


def holes(rows):
    return [(i, j) for i, j in combinations(range(len(rows)), 2)
            if not (rows[i] >> j | rows[j] >> i) & 1]


def classes(weights):
    offset = 0
    groups = []
    for size in weights:
        groups.append(tuple(range(offset, offset + size)))
        offset += size
    return groups


def expand(template, weights, internal="transitive"):
    groups = classes(weights)
    masks = [sum(1 << v for v in group) for group in groups]
    rows = []
    for i, group in enumerate(groups):
        exterior = sum(masks[j] for j in members(template[i]))
        for k, v in enumerate(group):
            if internal == "cycle":
                within = 1 << group[(k + 1) % len(group)]
            else:
                within = masks[i] & ~((2 << v) - 1)
            rows.append(exterior | within)
    return tuple(rows)


def crossing(rows, side):
    full = (1 << len(rows)) - 1
    other = full ^ side
    f = sum((rows[i] & other).bit_count() for i in members(side))
    b = sum((rows[j] & side).bit_count() for j in members(other))
    h = side.bit_count() * other.bit_count() - f - b
    return f, b, h


@lru_cache(maxsize=8192)
def ratio(cost, missing):
    if missing:
        return Fraction(cost, missing)
    return inf if cost else Fraction(0)


def band(n):
    return tuple(sum(1 << j for j in range(n) if j == i - 1 or j >= i + 3)
                 for i in range(n))


FIVE = (4, 8, 34, 65, 3, 26, 21)
BAND = band(7)
CYCLE = (2, 4, 8, 1)
