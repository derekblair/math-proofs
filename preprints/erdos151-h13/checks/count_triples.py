"""The count triples that the long-row restrictions leave at an edge count.

At 132 edges the long-row restrictions of `PartnerInventory` leave twelve
triples (t, p, s) of blanks, singletons and incidences, and Lean excludes
(6, 20, 36). This check lists the triples at 131 edges with the same
restrictions. Each restriction is a condition on the three counts, on the six
private groups and on the numbers of labels of two marks. A triple remains
when some sizes of the six groups and some numbers of double labels meet all
of them:

* every row has six to eight vertices, a group at most four;
* t <= 8, m + s + t <= 306, m <= 238 + t + p and m <= 256 + t + (groups of four);
* 312 <= m + 2s, 68 <= s + 2t + p, p <= 24, and p + t <= 28 from six blanks;
* no double at five blanks and 24 singletons, at most three at five blanks
  and 23 singletons, at most two at seven or eight blanks with 20 or 18;
* the contact bounds p <= 18 + g, 17 + g, 15 + g at the smallest group size g
  from six, seven and eight blanks, and p <= 19 + g at five blanks and at most
  37 incidences;
* at six blanks and 21 singletons at least 37 incidences and at most 262
  ordered edges; at seven blanks and 20 singletons at most 260; at eight
  blanks and 18 singletons at most 258;
* from 264 ordered edges four blanks need 37 incidences; five blanks and 23
  or 22 singletons need 37, and 23 singletons need 38 and at most 262;
* at six blanks, 20 singletons and 36 incidences every group has size three.

The non-singleton labels have two to six marks. The result is a superset of
the triples that have a configuration satisfying `PartnerInventory`: the
check does not place the labels on the marks. At 132 edges the list is the
documented twelve triples.
"""
from itertools import product

REMAINING_132 = {(2, 24, 40), (3, 23, 39), (3, 24, 38), (3, 24, 39), (4, 22, 38), (4, 23, 37),
                 (4, 23, 38), (4, 24, 37), (4, 24, 38), (5, 21, 37), (5, 22, 37), (6, 20, 36)}


def labels_exist(count, incidences, doubles_at_most):
    """Whether `count` labels of two to six marks can have `incidences` incidences
    with at most `doubles_at_most` labels of two marks."""
    for doubles in range(0, min(count, doubles_at_most) + 1):
        low = 2 * doubles + 3 * (count - doubles)
        high = 6 * count
        if low <= incidences <= high:
            return True
    return False


def groups_exist(t, p, s, m):
    """Whether some sizes of the six groups meet the restrictions on the groups."""
    incidences = s - p
    for groups in product(range(0, 5), repeat=6):
        if sum(groups) != p:
            continue
        if not sum(max(0, 6 - g) for g in groups) <= incidences <= sum(8 - g for g in groups):
            continue
        rich = sum(g == 4 for g in groups)
        if m > 256 + t + rich:
            continue
        least = min(groups)
        if t == 5 and s <= 37 and p > 19 + least:
            continue
        if t == 6 and p > 18 + least or t == 7 and p > 17 + least or t == 8 and p > 15 + least:
            continue
        if (t, p, s) == (6, 20, 36) and least < 3:
            continue
        return True
    return False


def remains(t, p, s, m):
    n2 = 34 - t - p
    if n2 < 0:
        return False
    limit = 10**9
    if (t, p) == (5, 24):
        limit = 0
    elif (t, p) == (5, 23):
        limit = 3
    elif (t, p) in ((7, 20), (8, 18)):
        limit = 2
    if not labels_exist(n2, s - p, limit):
        return False
    if not (t <= 8 and m + s + t <= 306 and m <= 238 + t + p):
        return False
    if not (312 <= m + 2 * s and 68 <= s + 2 * t + p and p <= 24 and (t < 6 or p + t <= 28)):
        return False
    if (t, p) == (5, 24) and m > 262:
        return False
    if (t, p) == (6, 21) and (s < 37 or m > 262):
        return False
    if (t, p) == (7, 20) and m > 260:
        return False
    if (t, p) == (8, 18) and m > 258:
        return False
    if m >= 264 and t == 4 and s < 37:
        return False
    if t == 5 and p in (22, 23) and s < 37:
        return False
    return groups_exist(t, p, s, m)


def triples(edges):
    m = 2 * edges
    return [(t, p, s) for t in range(9) for p in range(25) for s in range(0, 49)
            if remains(t, p, s, m)]


def main():
    at_132 = triples(132)
    assert set(at_132) == REMAINING_132, at_132
    print("132 edges:", len(at_132), "triples", at_132)
    at_131 = triples(131)
    for t in range(9):
        row = [(p, s) for (tt, p, s) in at_131 if tt == t]
        if row:
            print(f"131 edges, {t} blanks:", row)
    print("131 edges:", len(at_131), "triples")


if __name__ == "__main__":
    main()
