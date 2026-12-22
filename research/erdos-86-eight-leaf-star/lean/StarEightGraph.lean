import StarGeneralCount

open scoped BigOperators
open Finset
namespace CubeExtension
set_option maxHeartbeats 1000000

def vc (x : Vertex 8) : ZMod 2 := ∑ i, bit (x i)

theorem vc_flip (x : Vertex 8) (i : Fin 8) : vc (flip x i) = vc x + 1 := by
  have h (j : Fin 8) : bit (flip x i j) = bit (x j) + (if j=i then 1 else 0) := by
    by_cases hj : j=i <;> simp [flip, hj, bit_not]
  unfold vc
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem vc_switch (x : Vertex 8) (i : Fin 8) (p : ZMod 2) :
    vc (flip x i) = p+1 ↔ vc x = p := by simp [vc_flip]

def paritySide (p : ZMod 2) : Finset (Vertex 8) :=
  univ.filter fun x => vc x = p

def liveSide (p : ZMod 2) (w : Vertex 8 → Bool) : Finset (Vertex 8) :=
  univ.filter fun x => vc x = p ∧ w x = false

def sideHoles (p : ZMod 2) (w : Vertex 8 → Bool) : ℤ :=
  ∑ x, if vc x = p ∧ w x = true then 1 else 0

theorem side_card (p : ZMod 2) : (paritySide p).card = 128 := by
  have sm : ∀ c : ZMod 2, (if c=p then (1:ℤ) else 0)+(if c=p+1 then 1 else 0)=1 := by
    have h : ∀ c p : ZMod 2, (if c=p then (1:ℤ) else 0)+(if c=p+1 then 1 else 0)=1 := by decide
    exact fun c => h c p
  have tot : (∑ x : Vertex 8, if vc x=p then (1:ℤ) else 0) +
      (∑ x : Vertex 8, if vc x=p+1 then (1:ℤ) else 0) = 256 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [sm]
    simp
  have eqv : (∑ x : Vertex 8, if vc x=p then (1:ℤ) else 0) =
      (∑ x : Vertex 8, if vc x=p+1 then (1:ℤ) else 0) := by
    rw [← (flipEquiv (0:Fin 8)).sum_comp (fun x => if vc x=p+1 then (1:ℤ) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    change _ = if vc (flip x 0)=p+1 then 1 else 0
    simp [vc_switch]
  have cc : (∑ x : Vertex 8, if vc x=p then (1:ℤ) else 0) = ((paritySide p).card:ℤ) := by
    rw [← Finset.sum_filter]
    simp [paritySide]
  omega

theorem side_split (p : ZMod 2) (w : Vertex 8 → Bool) :
    ((liveSide p w).card:ℤ)+sideHoles p w = 128 := by
  have pt (x : Vertex 8) : (if vc x=p ∧ w x=false then (1:ℤ) else 0) +
      (if vc x=p ∧ w x=true then 1 else 0) = if vc x=p then 1 else 0 := by
    by_cases h : vc x=p <;> cases q : w x <;> simp [h,q]
  calc
    _ = ∑ x : Vertex 8, ((if vc x=p ∧ w x=false then (1:ℤ) else 0) +
                       (if vc x=p ∧ w x=true then 1 else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [liveSide, sideHoles]
    _ = _ := by
      simp_rw [pt]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; change ((paritySide p).card:ℤ) = 128; simp [side_card]

def sideMask (p : ZMod 2) (w : Vertex 8 → Bool) (x : Vertex 8) : ℤ :=
  if vc x=p ∧ w x=false then 1 else 0

theorem side_moment (e : Vertex 8 → Fin 8 → Bool) (sym : Sym e)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (p : ZMod 2) (w : Vertex 8 → Bool) :
    (∑ x ∈ liveSide p w, ffOp e (anyRetain w) x ^ 2)
      ≤ 8 * ((liveSide (p+1) w).card : ℤ) := by
  have mask (x : Vertex 8) (hx : x ∈ liveSide p w) :
      ffOp e (anyRetain w) x = ffOp e (sideMask (p+1) w) x := by
    have hp := (Finset.mem_filter.mp hx).2.1
    unfold ffOp
    apply Finset.sum_congr rfl
    intro i _
    cases h : w (flip x i) <;> simp [sideMask, anyRetain, vc_flip, hp, h]
  have mass : (∑ x : Vertex 8, sideMask (p+1) w x ^ 2) = ((liveSide (p+1) w).card:ℤ) := by
    simp_rw [sideMask]
    have q (x : Vertex 8) : (if vc x=p+1 ∧ w x=false then (1:ℤ) else 0)^2 =
        (if vc x=p+1 ∧ w x=false then (1:ℤ) else 0) := by split <;> decide
    simp_rw [q]
    rw [← Finset.sum_filter]
    simp [liveSide]
  calc
    _ = ∑ x ∈ liveSide p w, ffOp e (sideMask (p+1) w) x ^ 2 :=
      Finset.sum_congr rfl (fun x hx => by rw [mask x hx])
    _ ≤ ∑ x, ffOp e (sideMask (p+1) w) x ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [ff_moment e sym fr, mass]; rfl

#print axioms side_moment

def lostNeighbors (w : Vertex 8 → Bool) (x : Vertex 8) : ℤ :=
  ∑ i, starInd (w (flip x i))

theorem starInd_nonneg (a : Bool) : 0 ≤ starInd a := by cases a <;> decide

theorem lost_nonneg (w : Vertex 8 → Bool) (x : Vertex 8) : 0 ≤ lostNeighbors w x :=
  Finset.sum_nonneg (fun _ _ => starInd_nonneg _)

theorem lost_budget (p : ZMod 2) (w : Vertex 8 → Bool) :
    (∑ x ∈ liveSide p w, lostNeighbors w x) ≤ 8*sideHoles (p+1) w := by
  have hsub : liveSide p w ⊆ paritySide p := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have eqi (i : Fin 8) :
      (∑ x ∈ paritySide p, starInd (w (flip x i))) = sideHoles (p+1) w := by
    unfold paritySide sideHoles
    rw [Finset.sum_filter, ← (flipEquiv i).sum_comp
        (fun x => if vc x=p+1 ∧ w x=true then (1:ℤ) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    change (if vc x=p then starInd (w (flip x i)) else 0) =
      if vc (flip x i)=p+1 ∧ w (flip x i)=true then 1 else 0
    by_cases h : vc x=p <;> cases q : w (flip x i) <;> simp [vc_switch,h,q,starInd]
  calc
    _ ≤ ∑ x ∈ paritySide p, lostNeighbors w x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => lost_nonneg w x)
    _ = _ := by
      unfold lostNeighbors
      rw [Finset.sum_comm]
      simp_rw [eqi]
      simp [nsmul_eq_mul]

theorem field_even_if_unpunctured (e : Vertex 8 → Fin 8 → Bool) (w : Vertex 8 → Bool)
    (x : Vertex 8) (hz : lostNeighbors w x = 0) :
    Even (ffOp e (anyRetain w) x) := by
  have all (i : Fin 8) : w (flip x i) = false := by
    have C : starInd (w (flip x i)) ≤ lostNeighbors w x := by
      exact Finset.single_le_sum (f := fun j => starInd (w (flip x j)))
        (fun _ _ => starInd_nonneg _) (Finset.mem_univ i)
    cases h : w (flip x i)
    · rfl
    · simp [hz,h,starInd] at C
  have digit (s : Bool) : isign s = 2*starInd s-1 := by cases s <;> decide
  refine ⟨(∑ i, starInd (e x i))-4, ?_⟩
  unfold ffOp
  simp_rw [anyRetain, all, Bool.false_eq_true, if_false, mul_one, digit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

theorem field_with_overlap (t q : ℤ) (qp : 0 ≤ q) (even : q=0 → Even t) :
    6*t ≤ t^2+8+q := by
  by_cases h : q=0
  · have hne : t≠3 := by obtain ⟨a,ha⟩ := even h; omega
    rcases lt_or_gt_of_ne hne with a|a
    · have b : 0≤2-t := by omega
      have c : 0≤4-t := by omega
      nlinarith [mul_nonneg b c]
    · have b : 0≤t-2 := by omega
      have c : 0≤t-4 := by omega
      nlinarith [mul_nonneg b c]
  · have q1 : 1≤q := by omega
    nlinarith [sq_nonneg (t-3)]

theorem side_upper (e : Vertex 8 → Fin 8 → Bool) (sym : Sym e)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (p : ZMod 2) (w : Vertex 8 → Bool) :
    6*(∑ x ∈ liveSide p w, ffOp e (anyRetain w) x) ≤ 2048 - 8*sideHoles p w := by
  have h := Finset.sum_le_sum (s := liveSide p w) (fun x _ =>
     field_with_overlap _ _ (lost_nonneg w x) (field_even_if_unpunctured e w x))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at h
  have m := side_moment e sym fr p w
  have L := lost_budget p w
  have C := side_split p w
  have D := side_split (p+1) w
  omega

#print axioms side_upper

def liveDir (e : Vertex 8 → Fin 8 → Bool) (w : Vertex 8 → Bool)
    (x : Vertex 8) (i : Fin 8) : ℤ :=
  if w x=false ∧ w (flip x i)=false then isign (e x i) else 0

def sideWeight (p : ZMod 2) (e : Vertex 8 → Fin 8 → Bool) (w : Vertex 8 → Bool) : ℤ :=
  ∑ x ∈ liveSide p w, ffOp e (anyRetain w) x

theorem weight_exp (p : ZMod 2) (e : Vertex 8 → Fin 8 → Bool) (w : Vertex 8 → Bool) :
    sideWeight p e w = ∑ x, if vc x=p then ∑ i, liveDir e w x i else 0 := by
  unfold sideWeight liveSide
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : vc x=p
  · cases hw : w x
    · simp only [hp, hw, and_self, if_true]
      unfold ffOp
      apply Finset.sum_congr rfl
      intro i _
      cases h : w (flip x i) <;> simp [liveDir, anyRetain, hw,h]
    · simp only [hp, hw, if_true, Bool.true_eq_false, and_false, if_false]
      simp [liveDir, hw]
  · simp [hp]

theorem weight_eq (p : ZMod 2) (e : Vertex 8 → Fin 8 → Bool) (sym : Sym e)
    (w : Vertex 8 → Bool) : sideWeight p e w = sideWeight (p+1) e w := by
  rw [weight_exp, weight_exp]
  have ds (q : ZMod 2) (x : Vertex 8) :
      (if vc x=q then ∑ i, liveDir e w x i else 0) =
      ∑ i, if vc x=q then liveDir e w x i else 0 := by split <;> simp
  simp_rw [ds]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => if vc x=p+1 then liveDir e w x i else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (flipEquiv i).sum_comp (fun x => if vc x=p+1 then liveDir e w x i else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have k : flip (flip x i) i=x := flip_invol i x
  change (if vc x=p then liveDir e w x i else 0) =
    if vc (flip x i)=p+1 then liveDir e w (flip x i) i else 0
  simp [vc_switch, liveDir, sym x i, k, and_comm]

theorem all_colors (x : Vertex 8) : vc x=0 ∨ vc x=1 := by
  have h : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
  exact h (vc x)

theorem all_holes (w : Vertex 8 → Bool) : anyHoleCount w = sideHoles 0 w + sideHoles 1 w := by
  unfold anyHoleCount sideHoles
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases all_colors x with h|h <;> cases q : w x <;> simp [h,q]

theorem score_le_weights (e : Vertex 8 → Fin 8 → Bool) (w : Vertex 8 → Bool)
    (legal : ∀ x i, w x=true → w (flip x i)=true → e x i=false) :
    anyLayerScore e w ≤ sideWeight 0 e w + sideWeight 1 e w + 2*anyHoleCount w := by
  unfold anyLayerScore
  rw [weight_exp, weight_exp, ← Finset.sum_add_distrib]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro x _
  have C : (∑ i, if w x=w (flip x i) then isign (e x i) else 0) ≤ ∑ i, liveDir e w x i := by
    apply Finset.sum_le_sum
    intro i _
    cases h : w x <;> cases q : w (flip x i) <;> simp [h,q,liveDir]
    simp [isign,legal x i h q]
  rcases all_colors x with h|h <;> simpa [h] using C

#print axioms side_upper
#print axioms score_le_weights
end CubeExtension
