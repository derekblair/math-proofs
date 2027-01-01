"""Arithmetic and isolated endpoint application for the distance-two argument."""
from collections import Counter
from itertools import combinations, product
import sys


def test():
    charges = 0
    for d in range(9):
        q = 8-d
        assert d*q+q*(q-1) == 7*q
        for load in range(2 if d >= 7 else 0, 8*d+1):
            cost = load + q*(q-1)-2
            assert cost >= 0 and (d >= 6 or cost > 2)
            charges += 1
    assert 7*(34*8-262)-34*2 == 2
    print('degree and load cases',charges)

    # All triangle-free graphs on up to six vertices with no independent
    # triple. The order-six check is hereditary. Test every possible low
    # weighting against the expense from the induced graph alone at sixes.
    checks = Counter()
    for n in range(7):
        pairs = list(combinations(range(n),2))
        for graph in range(1 << len(pairs)):
            adj = [set() for _ in range(n)]
            for i,(a,b) in enumerate(pairs):
                if graph >> i & 1:
                    adj[a].add(b)
                    adj[b].add(a)
            if any((j in adj[i])+(k in adj[j])+(k in adj[i]) in (0,3)
                   for i,j,k in combinations(range(n),3)):
                continue
            assert n + adj.count(set()) <= 5
            for q in product((1,2),repeat=n):
                spent = sum(q[j] for i in range(n) if q[i] == 2 for j in adj[i])
                assert sum(q) <= 5+spent
                checks[n] += 1
    assert 6 not in checks
    print('remote weights by order',sorted(checks.items()))

    splits = 0
    for center, near, far in product(range(3), repeat=3):
        if center+near+far <= 2:
            assert 2+center+near+5+far < 10
            splits += 1
    print('expense splits',splits)
    from ast import literal_eval
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from endpoint103 import source
    data = source().split('def at131 : List Counts :=',1)[1].split('def belowSix',1)[0]
    profiles = [z for z in literal_eval(data.strip()) if z[0] < 6 and z[2] >= 40]
    clean = [(t,p,s) for t,p,s in profiles if s+2*t+p == 68]
    target = literal_eval(SOURCE.split('def nine108 : List Counts :=',1)[1].split('set_option',1)[0].strip())
    assert len(profiles) == 22 and len(clean) == len(set(clean)) == len(target) == 9
    assert sorted(clean) == sorted(target)
    print('of', len(profiles), 'with only singles and doubles', clean)


SOURCE = r"""import MathProofs.Erdos151.RamseyPattern108
import MathProofs.Erdos151.RamseyRadius108

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Endpoint100
open CutFloor104 (Next)
open Parity104 (deg)

/- A 76-edge cut at seven must give an eight leaving at most 68.
This is the unmarked finite test at 26/76, restricted to 131 edges. -/
def Strike108 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X) (v : Point),
    deg r.graph v = 7 → mass r.graph (dual r.graph univ v) = 152 →
    ∃ u, deg r.graph u = 8 ∧ mass r.graph (dual r.graph univ u) ≤ 136

theorem clean108 (strike : Strike108) (base : Tied105) (more : Next 55)
    {X : Point → Finset Point} (r : ResidualGraph 131 131 X) (out : ¬ Contains34 X)
    (cut : Cuts76 r.graph) (old : Cuts67 r.graph) :
    (∀ x, 7 ≤ deg r.graph x) ∧ (∀ x, 2 ≤ Parity104.load r.graph x) := by
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have firstCut : Copy67 := copy105 base
  have nextCut : Endpoint99.At131 := fun s v c => CutFloor104.next_cut more s v c
  have eight : CutFloor103.At r.graph 8 138 := by
    intro x d
    have := firstCut.cuts_of_floor r old out x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (nextCut r x ⟨d,by omega⟩)
  have seven : CutFloor103.At r.graph 7 154 := by
    intro x d
    have := cut x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    obtain ⟨u,du,bad⟩ := strike X r x d (by omega)
    have := eight u du
    omega
  have low := Radius108.seven r.thin34 m seven eight
  refine ⟨low,?_⟩
  intro x
  have := low x
  have cap : deg r.graph x ≤ 8 := r.thin34.deg (mem_univ x)
  have split := Parity104.split r.thin34 x
  have at7 := seven x
  have at8 := eight x
  omega

theorem labels108 {A : SimpleGraph Point} {L : Point → Label}
    (minimum : ∀ x, 7 ≤ deg A x) (degree : DegreeBudget A L 131) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 68 := by
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 2*(if (L x).card = 0 then 1 else 0) +
        (if (L x).card = 1 then 1 else 0) = 2 := by
    have hi : deg A x + max 1 (L x).card ≤ 9 := degree.1 x
    have := minimum x
    split_ifs <;> omega
  have t := sum_congr (s₁ := univ) rfl each
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  have eq : once L = univ.filter fun x => (L x).card = 1 := by ext x; simp [mem_once]
  rw [eq]
  exact t

def nine108 : List Counts :=
  [(0,24,44),(1,23,43),(1,24,42),(2,22,42),(2,23,41),(2,24,40),(3,21,41),(4,20,40),(3,22,40)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem filter108 :
    (forty131.filter (fun z => decide (z.2.2 + 2*z.1 + z.2.1 = 68))).length = 9 ∧
    ∀ z ∈ forty131, z.2.2 + 2*z.1 + z.2.1 = 68 → z ∈ nine108 := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
theorem endpoint131_radius (strike : Strike108) (base : Tied105) (more : Next 55)
    (test : Endpoint117 131 nine108) : Endpoint117 131 forty131 := by
  intro X r out L inv listed shape degree p budget cut old price sat upper floor charge contacts
  have n := labels108 (clean108 strike base more r out cut old).1 degree
  exact test X r out L inv (filter108.2 _ listed n)
    shape degree p budget cut old price sat upper floor charge contacts

end Erdos151.MarkSums"""


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    if sys.argv[1:] == ['--check']:
        test()
    elif len(sys.argv) == 1:
        print(SOURCE)
    else:
        raise SystemExit('usage: python3 -IB ring108.py [--check]')
