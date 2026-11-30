#!/usr/bin/env python3
"""Emit Lean proof candidates for complete certified sample-size slabs.

Pass the directed TSV from replay-finite-sharp.py. Use --first and --last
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
        L, N, lo, hi, gap = map(int, line.split())
        ends = slabs.setdefault((L, N), [])
        assert lo == (ends[-1] if ends else 0) and lo < hi and gap >= 0
        ends.append(hi)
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
        print(f"def intMass{L} : ℕ → ℕ := finiteChoiceMass {L} {N}")
        def goal(block):
            return (
                f"finiteSharpRouteCheck {L} {N} intMass{L} {block.left} {block.right} {block.name} = true"
            )
        for i in range(0, len(path), chunk):
            sub = path[i:i+chunk]
            b = Route(f"intPart{L}_{i//chunk}", path[i-1] if i else 0, sub[-1])
            print(f"def {b.name} : List ℕ := {lit(sub)}")
            print(f"theorem {b.proof} : {goal(b)} := by\n"
                  "  rw [← finiteSharpRouteCheck3_eq]\n  decide +kernel")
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
                c = Route(f"intJoin{L}_{level}_{i}", a.left, b.right)
                print(f"def {c.name} : List ℕ := {a.name} ++ {b.name}")
                print(f"theorem {c.proof} : {goal(c)} := by")
                print(f"  change {goal(c).replace(c.name, '('+a.name+' ++ '+b.name+')')}")
                print(f"  exact finiteSharpRoute_append (m:={a.right}) {a.proof} {b.proof}")
                joined.append(c)
            blocks = joined
            level += 1
        b = blocks[0]
        print(f"theorem intSlab{L}_checked : finiteSharpSlabOK {L} {N} := ⟨{b.name}, {b.proof}⟩")
        print(f"#print axioms intSlab{L}_checked")
    keys = list(slabs)
    start = keys[0][0]
    last = keys[-1][1]
    ends = [N for _,N in keys]
    assert all(N+1 == L2 for (_,N),(L2,_) in zip(keys,keys[1:]))
    key = f"{start}_{last}"
    print(f"def verifiedSlabEnds{key} : List ℕ := {lit(ends)}")
    print(f"theorem checkedSlabFamily{key} : ∀ L N, "
          f"(L,N) ∈ finiteSlabPairs {start} verifiedSlabEnds{key} → finiteSharpSlabOK L N := by")
    for i in reversed(range(len(keys))):
        L,N = keys[i]
        tail = f"(finiteSharpSlabs_none {N+1})" if i+1==len(keys) else f"h{N+1}"
        print(f"  have h{L} : ∀ L N, (L,N) ∈ finiteSlabPairs {L} {lit(ends[i:])} → finiteSharpSlabOK L N :=")
        print(f"    finiteSharpSlabs_cons (L:={L}) (N:={N}) (Ns:={lit(ends[i+1:])}) intSlab{L}_checked {tail}")
    print(f"  exact h{start}")
    print(f"#print axioms checkedSlabFamily{key}")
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
