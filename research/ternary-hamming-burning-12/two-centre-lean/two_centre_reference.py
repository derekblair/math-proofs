#!/usr/bin/env python3
"""Independent check of the two-centre criterion in H(n,3) for burning sequences of length L.

For every profile p = (aaa, aab, aba, abb, abc) of the first three centres:
  U = words with at most (n-L, n-L+1, n-L+2) agreements with the first three centres.
  If U exceeds the volume of the balls of radii L-4, ..., 0, the profile is excluded.
  Otherwise the fourth centre takes the symbol that the first three do not use on the
  aab, aba and abb columns (any symbol other than a on aaa columns) and histogram h on
  the abc columns; A(h) counts the words of U with at most n-L+3 agreements with it, and
  B(h) those with at most n-L+4 (the fifth centre). The profile is excluded when
  min_h A + min_h B > U + T, where T is the volume of the balls of radii L-6, ..., 0.

This script shares no code with the Lean evaluator: it runs a dense four-counter numpy
dynamic program. It needs numpy.

usage: two_centre_reference.py n L                 (all profiles; summary)
       two_centre_reference.py n L x,a,b,c,d       (one profile: U, min A, min B)
"""
import itertools
import sys
from math import comb

import numpy as np


def ball(n, r):
    return sum(comb(n, j) * 2 ** j for j in range(r + 1))


def run(cols, caps, start=None):
    """Dense DP: cols is a list of (first three symbols, fourth symbol); returns the array
    of word counts by agreement vector, clipped to the box `caps`."""
    if start is None:
        start = np.zeros(tuple(c + 1 for c in caps), dtype=np.int64)
        start[0, 0, 0, 0] = 1
    state = start
    for triple, fourth in cols:
        out = np.zeros_like(state)
        for s in "abc":
            inc = [int(s == triple[0]), int(s == triple[1]), int(s == triple[2]), int(s == fourth)]
            src = state[tuple(slice(0, state.shape[i] - inc[i]) for i in range(4))]
            out[tuple(slice(inc[i], state.shape[i]) for i in range(4))] += src
        state = out
    return state


KINDS = ["aaa", "aab", "aba", "abb", "abc"]
FRESH = {"aaa": "b", "aab": "c", "aba": "c", "abb": "c"}


def profile_values(n, L, p):
    c0 = n - L
    caps3 = (c0, c0 + 1, c0 + 2, c0)
    u = int(run([(k, "a") for k, m in zip(KINDS, p) for _ in range(m)], caps3).sum())
    minima = []
    for cap4 in (c0 + 3, c0 + 4):
        caps = (c0, c0 + 1, c0 + 2, cap4)
        pre = run([(k, FRESH[k]) for k, m in zip(KINDS[:4], p[:4]) for _ in range(m)], caps)
        best, d = None, p[4]
        for ha in range(d + 1):
            after_a = run([("abc", "a")] * ha, caps, pre)
            for hb in range(d - ha + 1):
                cols = [("abc", "b")] * hb + [("abc", "c")] * (d - ha - hb)
                v = int(run(cols, caps, after_a).sum())
                best = v if best is None else min(best, v)
        minima.append(best)
    return u, minima[0], minima[1]


def main():
    n, L = int(sys.argv[1]), int(sys.argv[2])
    vol3 = sum(ball(n, r) for r in range(L - 3))
    vol5 = sum(ball(n, r) for r in range(L - 5))
    if len(sys.argv) > 3:
        p = tuple(int(v) for v in sys.argv[3].split(","))
        assert len(p) == 5 and sum(p) == n
        u, a, b = profile_values(n, L, p)
        print(f"n={n} L={L} profile={p}: U={u} minA={a} minB={b} "
              f"A+B-U={a + b - u} T={vol5} volume(4..L)={vol3}")
        return
    profiles = [p for p in itertools.product(range(n + 1), repeat=5) if sum(p) == n]
    survivors, worst = 0, None
    for p in profiles:
        c0 = n - L
        u = int(run([(k, "a") for k, m in zip(KINDS, p) for _ in range(m)],
                    (c0, c0 + 1, c0 + 2, c0)).sum())
        if u > vol3:
            continue
        survivors += 1
        u, a, b = profile_values(n, L, p)
        margin = a + b - u - vol5
        if worst is None or margin < worst[0]:
            worst = (margin, p, u, a, b)
        if margin <= 0:
            print("NOT EXCLUDED", p, u, a, b)
    print(f"n={n} L={L}: profiles={len(profiles)} survivors={survivors} "
          f"volume(4..L)={vol3} T={vol5}")
    print(f"smallest margin A+B-U-T = {worst[0]} at profile {worst[1]} "
          f"(U={worst[2]}, minA={worst[3]}, minB={worst[4]})")


if __name__ == "__main__":
    main()
