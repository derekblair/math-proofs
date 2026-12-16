import MathProofs.SchreierDipole.Strip
import MathProofs.SchreierDipole.Three

namespace SchreierDipole.Strip
open scoped IsMulCommutative

theorem rectangle {L : AddSubgroup Site} (along : Along L ⟨0,3,4⟩)
    (wide : ClearTo L 3 3) {p : Site} (r : Ribbon.rect p) (m : p ∈ L) : p = 0 := by
  have vert : ((0,3) : Site) ∈ L := along.1
  have vmin : ∀ j : ℤ, 0 < j → j < 3 → (0,j) ∉ L := along.2
  have exclude (i j : ℤ) (a : 0 < i) (b : i ≤ 3) (c : j.natAbs ≤ 2)
      (e : (i,j) ∈ L) : False := by
    by_cases hj : j < 0
    · have h := L.add_mem e vert
      rw [show (i,j) + ((0,3) : Site) = (i,j+3) by simp] at h
      exact wide i a b (j+3) (by omega) (by omega) h
    · exact wide i a b j (by omega) (by omega) e
  obtain ⟨i,j⟩ := p
  change i.natAbs ≤ 3 ∧ j.natAbs ≤ 2 ∧ (i+j).natAbs ≤ 3 at r
  have hi : i = 0 := by
    rcases lt_trichotomy i 0 with a|a|a
    · exact False.elim (exclude (-i) (-j) (by omega) (by omega) (by omega) (L.neg_mem m))
    · exact a
    · exact False.elim (exclude i j a (by omega) r.2.1 m)
  subst i
  have hj : j = 0 := by
    rcases lt_trichotomy j 0 with a|a|a
    · exact False.elim (vmin (-j) (by omega) (by omega) (L.neg_mem m))
    · exact a
    · exact False.elim (vmin j a (by omega) m)
  subst j
  rfl

variable {G : Type*} [Group G] [IsMulCommutative (commutator G)]
    (H : Subgroup G) (x y : G)

/-- Fourteen pairs of opposite differences suffice in the local argument. -/
theorem fourteen (clear : ∀ p, Ribbon.rect p → p ∈ periods H x y → p = 0) :
    Short (Edge H x y) :=
  Ribbon.short (chart H x y Ribbon.rect clear)

theorem free_three (h : Flat.free (periods H x y) 3) : Short (Edge H x y) := by
  apply fourteen
  intro p hp mem
  apply h p mem
  simp only [Flat.radius, max_le_iff]
  exact ⟨⟨hp.1, Nat.le_trans hp.2.1 (by decide)⟩,hp.2.2⟩

/-- A 16- or 32-cycle in the three-row band, without a finiteness hypothesis. -/
theorem three_rows (along : Along (periods H x y) ⟨0,3,4⟩)
    (wide : ClearTo (periods H x y) 3 3) : Short (Edge H x y) :=
  fourteen H x y (fun _ => rectangle along wide)

/-- The same words work for slope three, with the two marks exchanged. -/
theorem slope_three (along : Along (periods H x y) ⟨3,1,9⟩)
    (wide : ClearTo (periods H x y) 1 9) : Short (Edge H x y) := by
  have free (p : Site) (r : Ribbon.rect p) (m : marked y x p ∈ stabilizerImage H) :
      p = 0 := by
    let L := periods H x y
    have h : (p.2,p.1) ∈ L := by
      change marked x y _ ∈ stabilizerImage H
      rw [show marked x y (p.2,p.1) = marked y x p from mul_comm _ _]
      exact m
    have a : ((-3,1) : Site) ∈ L := along.1
    let u := 3*p.1 + p.2
    have e : (p.2,p.1) - p.1 • ((-3,1) : Site) = (u,0) := by
      ext <;> simp [u]
      omega
    have m' : (u,0) ∈ L := e ▸ L.sub_mem h (L.zsmul_mem a p.1)
    unfold Ribbon.rect at r
    have hu : u = 0 := by
      have bound : -9 ≤ u ∧ u ≤ 9 := by unfold u; omega
      rcases lt_trichotomy u 0 with t|t|t
      · exact False.elim (wide (-u) (by omega) (by omega) 0 (by decide) (by decide) (L.neg_mem m'))
      · exact t
      · exact False.elim (wide u t (by omega) 0 (by decide) (by decide) m')
    unfold u at hu
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
  have eq : Edge H y x = Edge H x y := by
    funext a b
    rcases a with ⟨_|_,a⟩ <;> rcases b with ⟨_|_,b⟩ <;> simp [Edge,or_comm]
  rw [← eq]
  exact Ribbon.short (chart H y x Ribbon.rect free)

def Remaining (L : AddSubgroup Site) : Prop :=
  ∃ m ∈ models, m.rows ≠ 3 ∧ m.slope ≠ 3 ∧ Along L m ∧ ClearTo L m.rows m.width

theorem narrow (h : Long (periods H x y)) :
    Short (Edge H x y) ∨ Remaining (periods H x y) := by
  obtain ⟨m,hm,a,c⟩ := h
  by_cases r : m.rows = 3
  · have unique : ∀ t ∈ models, t.rows = 3 → t = ⟨0,3,4⟩ := by decide
    obtain rfl := unique m hm r
    exact Or.inl (three_rows H x y a (fun i hi hi' => c i hi (by change i ≤ 3 at hi'; change i ≤ 4; omega)))
  by_cases s : m.slope = 3
  · have unique : ∀ t ∈ models, t.slope = 3 → t = ⟨3,1,9⟩ := by decide
    obtain rfl := unique m hm s
    exact Or.inl (slope_three H x y a c)
  exact Or.inr ⟨m,hm,r,s,a,c⟩

end SchreierDipole.Strip
