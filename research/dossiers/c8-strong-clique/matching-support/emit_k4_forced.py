"""Emit the actual graph closure of the forced-singleton domain at cap six."""
from itertools import combinations
from pathlib import Path
import json
import sys

datum=next(x for x in json.loads(Path(sys.argv[2]).read_text()) if x[:2]==[286,6])
row,cap,types,rt,nodes=datum
assert nodes==[[7,'forced',[]]] and rt==0
g=list(map(int,Path(sys.argv[1]).read_text().splitlines()[row].split(';')[0].split()[2:]))
assert len(g)==8
roots=[a.bit_length()-1 for a,p in types if a==p and a.bit_count()==1]
assert len(roots)==len(types)
def path(i,j,length):
    def go(v,rest,n,seq):
        if n==1:return seq+[j] if g[v]>>j&1 else None
        for u in sorted(rest):
            if g[v]>>u&1 and (p:=go(u,rest-{u},n-1,seq+[u])):
                return p
    return go(i,set(range(8))-{i,j},length,[i])
def word(seq):
    assert len(seq)==len(set(seq))==8
    return sum(a<<(4*i) for i,a in enumerate(seq))
P=[(i,j,word([8]+p)) for i,j in combinations(range(8),2) if (p:=path(i,j,6))]
B=[(i,j,word([8]+path(i,j,5)+[9])) for i in roots for j in roots if i!=j and not g[i]>>j&1]
print('''namespace C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
''')
print(f'def forced286Chart : Graph := {g}')
print('def forced286Roots : Finset (Fin 8) := {' + ','.join(map(str,roots))+'}')
print('def forced286Paths : List (ContactPath 4) := ['+', '.join(f'⟨{i},{j},{w}⟩' for i,j,w in P)+']')
print('def forced286Bridge (i j : Fin 8) : Nat :=')
for i,j,w in B: print(f'  if i = {i} ∧ j = {j} then {w} else')
print('  0')
print('''
theorem forced286Upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (amb : ∀ i j : Fin 8, adj forced286Chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (cap : ∀ v, G.degree v ≤ 6) : H.edgeFinset.card ≤ 23 := by
  have len : forced286Chart.length = 8 := by decide +kernel
  have high : ∀ i : Fin 8, adj forced286Chart i.val 8 = false ∧
      adj forced286Chart i.val 9 = false := by decide +kernel
  have zero : OutsideZero (k := 4) forced286Chart := by decide +kernel
  have hpaths : forced286Paths.all (fun p => cycleWitness
      (oneOutsideGraph forced286Chart p.left p.right) p.cycle) = true := by decide +kernel
  have forms : ∀ s ∈ pairedMaskBank forced286Chart 6 forced286Paths,
      ∃ j ∈ forced286Roots, s = {j} := by decide +kernel
  refine singleton_clique_stock_bound (k := 4) forced286Chart c len high amb hpair sub strong
    cover free 6 23 cap forced286Roots ?_ ?_ ?_
  · intro i x off e
    have hi := (mem_contacts c x i).mpr e
    have use : (contacts H c x).Nonempty := ⟨i,hi⟩
    have ht := actual_mask_in_bank (k := 4) forced286Chart c x off len amb zero hpair sub strong
      free 6 cap forced286Paths (fun t hp => List.all_eq_true.mp hpaths t hp)
      _ (pairedMaskBank_complete forced286Chart 6 forced286Paths) use
    obtain ⟨j,hj,he⟩ := forms _ ht
    have hin := true_subset (k := 4) c x sub hi
    rw [he] at hin
    have eq := mem_singleton.mp hin
    subst j
    exact ⟨hj,he⟩
  · intro i hi j hj ij non
    have test : ∀ a ∈ forced286Roots, ∀ b ∈ forced286Roots, a ≠ b →
      adj forced286Chart a.val b.val = false →
      cycleWitness (twoOutsideGraph (k := 4) forced286Chart [a] [b] true) (forced286Bridge a b) = true := by
      decide +kernel
    exact ⟨forced286Bridge i j, test i hi j hj ij non⟩
  · decide +kernel

#print axioms forced286Upper
end C8Skeleton.ContactMask''')
