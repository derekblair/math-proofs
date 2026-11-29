import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi

namespace PrescribedCoverAlgebra

open scoped BigOperators
universe u v
variable {E : Type u} {V : Type v}

abbrev Bit := ZMod 2

def Even (incident : V → Finset E) (f : E → Bit) : Prop :=
  ∀ v, ∑ e ∈ incident v, f e = 0

theorem Even.add {inc : V → Finset E} {f g : E → Bit}
    (hf : Even inc f) (hg : Even inc g) : Even inc (f+g) := by
  intro v
  change ∑ e ∈ inc v, (f e+g e) = 0
  rw [Finset.sum_add_distrib,hf v,hg v,add_zero]

theorem Even.sum {I : Type*} (inc : V → Finset E) (s : Finset I)
    (f : I → E → Bit) (hf : ∀ i ∈ s, Even inc (f i)) :
    Even inc (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Even]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

def use (b : Bit) : Nat := if b=1 then 1 else 0

private theorem per_edge :
    ∀ (a b c j : Bit),
    (a=0 ∧ b=0 → c=1) →
    (c=1 → (j=1 ↔ a=0 ∧ b=0)) →
    use (a+(c+j))+use (b+(c+j))+use ((a+b)+(c+j))+use j+use c=2 := by
  decide

def FiveCover (inc : V → Finset E) (p q r s t : E → Bit) : Prop :=
  Even inc p ∧ Even inc q ∧ Even inc r ∧ Even inc s ∧ Even inc t ∧
  ∀ e, use (p e)+use (q e)+use (r e)+use (s e)+use (t e)=2

/-- The pointwise, cycle-space part of the prescribed 5-cover lifting
argument. The first two even edge indicators are the coordinates of a
four-element-group flow on the original edges, possibly zero on the
prescribed cycle. Each zero edge has a fundamental even set that
contains no other prescribed edge. -/
theorem prescribed_five_algebra [Fintype E] [DecidableEq E] (inc : V → Finset E)
    (a b c : E → Bit) (ha : Even inc a) (hb : Even inc b) (hc : Even inc c)
    (hz : ∀ e, a e=0 ∧ b e=0 → c e=1)
    (fundamental : ∀ e, c e=1 ∧ a e=0 ∧ b e=0 →
      ∃ g : E → Bit, Even inc g ∧ ∀ x, c x=1 → g x=(if x=e then 1 else 0)) :
    ∃ p q r s : E → Bit, FiveCover inc p q r s c := by
  classical
  let zs : Finset E := Finset.univ.filter fun e => c e=1 ∧ a e=0 ∧ b e=0
  have mem (e : E) : e ∈ zs ↔ c e=1 ∧ a e=0 ∧ b e=0 := by simp [zs]
  have avail (e : E) (he : e∈zs) := fundamental e ((mem e).mp he)
  let g (e : E) : E → Bit := if he : e∈zs then (avail e he).choose else 0
  have gf (e : E) (he : e∈zs) : Even inc (g e) ∧
      ∀ x, c x=1 → g e x=(if x=e then 1 else 0) := by
    simpa only [g,dif_pos he] using (avail e he).choose_spec
  let s := ∑ e ∈ zs, g e
  have hs : Even inc s := Even.sum inc zs g fun e he => (gf e he).1
  let j := c+s
  have hj : Even inc j := hc.add hs
  refine ⟨a+j,b+j,(a+b)+j,s,ha.add hj,hb.add hj,(ha.add hb).add hj,hs,hc,?_⟩
  intro e
  change use (a e+(c e+s e))+use (b e+(c e+s e))+
    use ((a e+b e)+(c e+s e))+use (s e)+use (c e)=2
  apply per_edge _ _ _ _ (hz e)
  intro he
  have hs' : s e = if e∈zs then 1 else 0 := by
    dsimp only [s]
    rw [Finset.sum_apply]
    calc
      (∑ x ∈ zs, g x e) = ∑ x ∈ zs, (if e=x then 1 else 0) :=
        Finset.sum_congr rfl (fun x hx => (gf x hx).2 e he)
      _ = (if e∈zs then 1 else 0) := by simp
  rw [hs']
  by_cases h : e∈zs
  · have hb := (mem e).mp h
    simp [h,hb.2.1,hb.2.2]
  · have hnot : ¬(a e=0 ∧ b e=0) := fun hb => h ((mem e).mpr ⟨he,hb⟩)
    simp [h,hnot]

#print axioms per_edge
#print axioms prescribed_five_algebra
end PrescribedCoverAlgebra
