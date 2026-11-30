#!/usr/bin/env python3
"""Single source of truth for the 392 Stage 3b+ LeafSpecD6 leaves."""

import sys
from typing import Dict, List, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_serializer import LeafSpecD6

MAX_O_R9: Dict[Tuple[int, int, int], int] = {
    (0, 4, 3): 5,
    (0, 5, 2): 4,
    (1, 4, 2): 3,
    (1, 3, 3): 2,
    (2, 3, 2): 1,
    (3, 2, 2): 0,
}


def profiles6(r0: int) -> List[Tuple[int, int, int]]:
    res: List[Tuple[int, int, int]] = []
    for k11 in range(max(0, r0 - 1)):
        for k10 in range(max(0, r0 - 1 - k11)):
            k01 = r0 - 2 - k11 - k10
            if k11 + k10 <= 5 and k11 + k01 <= 5 and k01 <= k10:
                res.append((k11, k10, k01))
    return res


def leaf_key_d6(spec: LeafSpecD6) -> Tuple[int, int, int, int, int, int, int]:
    if spec.kind == "unsplit":
        return (spec.n, spec.r0, 0, 0, 0, 0, 0)
    if spec.kind == "light":
        return (spec.n, spec.r0, 1, spec.k11, spec.k10, spec.k01, 1 if spec.use_t2m else 0)
    if spec.kind == "r12Light":
        return (spec.n, spec.r0, 2, 0, 0, 0, 0)
    raise ValueError(spec.kind)


def build_stage3b_specs() -> List[LeafSpecD6]:
    specs: List[LeafSpecD6] = []

    for n in range(7, 23):
        specs.append(LeafSpecD6(n=n, r0=6, kind="unsplit"))

    for n in range(7, 12):
        specs.append(LeafSpecD6(n=n, r0=7, kind="unsplit"))
    for n in range(12, 22):
        for k11, k10, k01 in profiles6(7):
            specs.append(
                LeafSpecD6(
                    n=n, r0=7, kind="light",
                    k11=k11, k10=k10, k01=k01,
                    use_t2m=(k11 == 0 and n <= 24),
                )
            )
    for n in range(22, 27):
        specs.append(LeafSpecD6(n=n, r0=7, kind="unsplit"))

    for n in range(8, 31):
        for k11, k10, k01 in profiles6(8):
            specs.append(
                LeafSpecD6(
                    n=n, r0=8, kind="light",
                    k11=k11, k10=k10, k01=k01,
                    use_t2m=(k11 == 0 and n <= 24),
                )
            )

    for n in range(9, 15):
        for p in profiles6(9):
            k11, k10, k01 = p
            if n - 9 <= MAX_O_R9[p]:
                specs.append(
                    LeafSpecD6(
                        n=n, r0=9, kind="light",
                        k11=k11, k10=k10, k01=k01,
                        use_t2m=(k11 == 0 and n <= 24),
                    )
                )

    for n in range(10, 13):
        for k11, k10, k01 in profiles6(10):
            if not (k11 >= 2 and n > 10):
                specs.append(
                    LeafSpecD6(
                        n=n, r0=10, kind="light",
                        k11=k11, k10=k10, k01=k01,
                        use_t2m=(k11 == 0 and n <= 24),
                    )
                )

    for n in range(11, 14):
        for k11, k10, k01 in profiles6(11):
            specs.append(
                LeafSpecD6(
                    n=n, r0=11, kind="light",
                    k11=k11, k10=k10, k01=k01,
                    use_t2m=(k11 == 0 and n <= 24),
                )
            )

    for n in range(12, 14):
        specs.append(LeafSpecD6(n=n, r0=12, kind="r12Light", use_t2m=False))

    specs.sort(key=leaf_key_d6)
    assert len(specs) == 392, f"Expected 392 specs, got {len(specs)}"
    ids = [s.leaf_id for s in specs]
    assert len(set(ids)) == 392, "Duplicate leaf_id in Stage 3b+ specs"
    return specs


if __name__ == "__main__":
    all_specs = build_stage3b_specs()
    print(f"Stage 3b+ specs OK: {len(all_specs)} leaves, {len({(s.n, s.r0) for s in all_specs})} cells")
