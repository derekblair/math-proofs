#!/usr/bin/env python3
"""Emit Lean proof candidates for complete certified sample-size slabs.

Pass the directed TSV from replay-finite-curvature.py. Use --first and --last
to select whole slabs by left endpoint, or omit for the full cover.
Checks are ordinary decide +kernel in the generated Lean source.
"""
from argparse import ArgumentParser
from collections import OrderedDict
from dataclasses import dataclass
from pathlib import Path

@dataclass(frozen=True)
class Route:
    name: str
    left: int
    right: int

    @property
    def proof(self):
        return self.name + "_checked"

def lit(numbers):
    return "[" + ",".join(map(str, numbers)) + "]"

def leaves(path):
    slabs = OrderedDict()
    for line in path.read_text().splitlines():
        if line.startswith("checked "):
            break
        L, N, lo, hi, gap, method = map(int, line.split())
        ends = slabs.setdefault((L, N), [])
        assert lo == (ends[-1][0] if ends else 0) and lo < hi and gap >= 0
        assert method in (0,1) and (not method or lo>0)
        ends.append((hi,method))
    assert slabs
    return slabs

def emit(slabs, chunk):
    print("""namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0""")
    for (L,N), path in slabs.items():
        blocks = []
        print(f"def mixMass{L} : ℕ → ℕ := finiteChoiceMass {L} {N}")
        def goal(block):
            return (
                f"finiteMixedRoute {L} {N} mixMass{L} {block.left} {block.right} {block.name} = true"
            )
        for i in range(0, len(path), chunk):
            sub = path[i:i+chunk]
            b = Route(f"mixPart{L}_{i//chunk}", path[i-1][0] if i else 0, sub[-1][0])
            points="["+",".join(f"({u},{'true' if method else 'false'})" for u,method in sub)+"]"
            print(f"def {b.name} : List (ℕ×Bool) := {points}")
            print(f"theorem {b.proof} : {goal(b)} := by decide +kernel")
            print(f"#print axioms {b.proof}")
            blocks.append(b)
        level = 0
        while len(blocks) > 1:
            joined = []
            for i in range(0, len(blocks), 2):
                a = blocks[i]
                if i+1 == len(blocks):
                    joined.append(a)
                    continue
                b = blocks[i+1]
                assert a.right == b.left
                c = Route(f"mixJoin{L}_{level}_{i}", a.left, b.right)
                print(f"def {c.name} : List (ℕ×Bool) := {a.name} ++ {b.name}")
                print(f"theorem {c.proof} : {goal(c)} := by")
                print(f"  change {goal(c).replace(c.name, '('+a.name+' ++ '+b.name+')')}")
                print(f"  exact finiteMixedRoute_append (m:={a.right}) {a.proof} {b.proof}")
                joined.append(c)
            blocks = joined
            level += 1
        b = blocks[0]
        if L >= 1600:
            # Give Lean a checked numeral for the sqrt-derived terminal bound.
            # Do not depend on elaborator definitional reduction across the route.
            print(f"theorem mixSlab{L}_checked : finiteMixedSlabOK {L} {N} := by")
            print("  unfold finiteMixedSlabOK")
            print(f"  rw [show finiteSharpCap {L} {N} = {b.right} by decide +kernel]")
            print(f"  exact ⟨{b.name}, {b.proof}⟩")
        else:
            print(f"theorem mixSlab{L}_checked : finiteMixedSlabOK {L} {N} := ⟨{b.name}, {b.proof}⟩")
        print(f"#print axioms mixSlab{L}_checked")
    keys = list(slabs)
    start = keys[0][0]
    last = keys[-1][1]
    ends = [N for _,N in keys]
    assert all(N+1 == L2 for (_,N),(L2,_) in zip(keys,keys[1:]))
    key = f"{start}_{last}"
    print(f"def mixedSlabEnds{key} : List ℕ := {lit(ends)}")
    print(f"theorem checkedMixedFamily{key} : ∀ L N, "
          f"(L,N) ∈ finiteSlabPairs {start} mixedSlabEnds{key} → finiteMixedSlabOK L N := by")
    for i in reversed(range(len(keys))):
        L,N = keys[i]
        tail = f"(finiteMixedSlabs_none {N+1})" if i+1==len(keys) else f"h{N+1}"
        print(f"  have h{L} : ∀ L N, (L,N) ∈ finiteSlabPairs {L} {lit(ends[i:])} → finiteMixedSlabOK L N :=")
        print(f"    finiteMixedSlabs_cons (L:={L}) (N:={N}) (Ns:={lit(ends[i+1:])}) mixSlab{L}_checked {tail}")
    print(f"  exact h{start}")
    print(f"#print axioms checkedMixedFamily{key}")
    print("end AgrawalIV1\n", end="")

if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("tsv", type=Path)
    p.add_argument("--first", type=int, default=1)
    p.add_argument("--last", type=int, default=5599)
    p.add_argument("--chunk", type=int, default=12)
    args = p.parse_args()
    assert args.chunk > 0
    rows = {k:v for k,v in leaves(args.tsv).items() if args.first <= k[0] <= args.last}
    assert rows
    emit(rows, args.chunk)
