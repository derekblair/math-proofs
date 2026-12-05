from pathlib import Path
import json
from itertools import combinations
D=json.loads(Path('PAIR-CONNECTED.json').read_text())
def fmt(o):
 if isinstance(o,tuple):return '('+','.join(map(fmt,o))+')'
 if isinstance(o,list):return '['+','.join(map(fmt,o))+']'
 return str(o)
T=D['T']
sets=[D['nonaffine_seed'],*D['trace']]
history=[];depth=[0]*27;bidx=[0]*27;wp=[0]*27;wq=[0]*27
for h,L in enumerate(sets):
 for v in L:
  depth[v]=h
  if h:
   b=next(i for i,t in enumerate(T) if v in t and set(t)-{v}<=set(history))
   bidx[v]=b; wp[v],wq[v]=sorted(set(T[b])-{v})
 history.extend(L)
s=Path('TemplateData.lean').read_text().split('def tris')[0]
# Keep original bounded point/class types, but independent namespace.
s=s.replace('namespace TwoLine','namespace ConnectedPair')
s+='\n'.join([
 'def tris : Array Triple := #'+fmt(list(map(tuple,D['T']))),
 'def labels : Array Vec := #'+fmt(list(map(tuple,D['labels']))),
 'def axes : Array Vec := #'+fmt(list(map(tuple,D['normals']))),
 'def cert : Array (Array (List Bd)) := #['+','.join('#'+fmt(a) for a in D['cert'])+']',
 'def ranks : Array (Array Nat) := #['+','.join('#'+fmt(a) for a in D['ranks'])+']',
 'def parents : Array (Array Pt) := #['+','.join('#'+fmt(a) for a in D['parents'])+']',
 'def depth : Array Nat := #'+fmt(depth),
 'def blockIdx : Array Bd := #'+fmt(bidx),
 'def vl : Array Pt := #'+fmt(wp),
 'def vr : Array Pt := #'+fmt(wq),
 'end ConnectedPair',''])
Path('ConnectedData.lean').write_text(s)
s=Path('TemplateProof.lean').read_text()
s=s.replace('import WitnessData','import ConnectedData').replace('namespace TwoLine','namespace ConnectedPair').replace('end TwoLine','end ConnectedPair')
s=s.replace('abbrev rank (p : Pt) : Nat := ranks.getD p.val 0','abbrev rank (l : Two) (p : Pt) : Nat := (ranks.getD l.val #[]).getD p.val 0')
s=s.replace('abbrev up (p : Pt) : Pt := parents.getD p.val 0','abbrev up (l : Two) (p : Pt) : Pt := (parents.getD l.val #[]).getD p.val 0')
s=s.replace("(cert.getD l.val [])","(cert.getD l.val #[])")
s=s[:s.index('theorem parent_descent')]+'''
theorem parent_descent : ∀ (l : Two) (v : Pt), v ≠ 0 →
    rank l (up l v) < rank l v ∧ Adj l (up l v) v := by decide

theorem connected_at_zero (l : Two) (v : Pt) : Relation.ReflTransGen (Adj l) 0 v := by
  apply (measure (rank l)).wf.induction v
  intro w ih
  by_cases h : w = 0
  · subst w
    exact .refl
  · obtain ⟨decr, e⟩ := parent_descent l w h
    exact (ih (up l w) decr).tail e

abbrev D (p : Pt) : Nat := depth.getD p.val 0
abbrev L (p : Pt) : Pt := vl.getD p.val 0
abbrev R (p : Pt) : Pt := vr.getD p.val 0
abbrev C (p : Pt) : Bd := blockIdx.getD p.val 0
abbrev Seed (p : Pt) := p = 0 ∨ p = 1 ∨ p = 9

theorem close_step : ∀ p : Pt, ¬ Seed p →
    D (L p) < D p ∧ D (R p) < D p ∧ L p ≠ R p ∧
    member (L p) (block (C p)) = true ∧ member (R p) (block (C p)) = true ∧
    member p (block (C p)) = true := by decide

/-- Every block-closed set containing points 0,1,9 is the entire system. -/
theorem closure_is_everything (S : Pt → Prop) (h0 : S 0) (h1 : S 1) (h9 : S 9)
    (closed : ∀ x y z : Pt, ∀ b : Bd, x ≠ y →
       member x (block b) = true → member y (block b) = true → member z (block b) = true →
       S x → S y → S z) (p : Pt) : S p := by
  apply (measure D).wf.induction p
  intro v IH
  by_cases h : Seed v
  · rcases h with h | h | h
    · simpa only [h] using h0
    · simpa only [h] using h1
    · simpa only [h] using h9
  · obtain ⟨d1,d2,hn,hl,hr,hv⟩ := close_step v h
    exact closed _ _ _ _ hn hl hr hv (IH _ d1) (IH _ d2)

/-- Stronger two-line witness: both true projective lines have connected omitted-block graphs,
and the underlying STS has a three-point closure equal to all 27 points. -/
theorem compatible_connected_pair :
    (∀ v : Role, IsNormalized (label v)) ∧
    (∀ j k : Role, label j = label k → j = k) ∧
    (∀ a b c : Fin 3, IsNormalized (a,b,c) → ∃ v : Role, label v = (a,b,c)) ∧
    (∀ l : Two, IsNormalized (normal l)) ∧
    normal 0 ≠ normal 1 ∧
    (∀ l : Two, (List.finRange 13).countP (onLine l) = 4) ∧
    (List.finRange 13).countP (fun a => onLine 0 a && onLine 1 a) = 1 ∧
    (∀ b : Bd, (block b).1 < (block b).2.1 ∧ (block b).2.1 < (block b).2.2) ∧
    (∀ p q : Pt, p < q →
      (List.finRange 117).countP (fun b => member p (block b) && member q (block b)) = 1) ∧
    (∀ r : Role, Parallel (base r)) ∧
    (∀ b : Bd, ((List.finRange 13).flatMap base).count b = 1) ∧
    (∀ (l : Two) (i : Nine), Parallel (ortho l i)) ∧
    (∀ (l : Two) (i : Nine) (r : Role),
      (ortho l i).countP (fun b => origin b == r) = if onLine l r then 0 else 1) ∧
    (∀ (l : Two) (b : Bd), ((List.finRange 9).flatMap (ortho l)).count b =
      if onLine l (origin b) then 0 else 1) ∧
    (∀ i j : Nine, (ortho 0 i).countP (fun b => (ortho 1 j).contains b) ≤ 1) ∧
    (∀ l : Two, ∀ v : Pt, Relation.ReflTransGen (Adj l) 0 v) ∧
    (∀ S : Pt → Prop, S 0 → S 1 → S 9 →
       (∀ x y z : Pt, ∀ b : Bd, x ≠ y →
       member x (block b) = true → member y (block b) = true → member z (block b) = true →
       S x → S y → S z) → ∀ p : Pt, S p) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := projective_labels
  exact ⟨a,b,c,d,e,f,g,steiner.1,steiner.2,base_resolution.1,base_resolution.2,
      orthogonal.1,orthogonal.2.1,orthogonal.2.2,compatible,connected_at_zero,closure_is_everything⟩

#print axioms compatible_connected_pair
#print axioms connected_at_zero
#print axioms closure_is_everything
end ConnectedPair
'''
Path('ConnectedProof.lean').write_text(s)
