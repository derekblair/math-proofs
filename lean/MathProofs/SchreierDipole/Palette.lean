import MathProofs.SchreierDipole.Radius

/-! Permuting the three matching labels reduces the short relations
to three torsion cases and two slopes. -/
namespace SchreierDipole.Palette

def forms : List Site := [(0,1), (0,2), (0,3), (-2,1), (-3,1)]

def fits (d : Site) : Prop := d ∈ forms ∨ -d ∈ forms

instance (d : Site) : Decidable (fits d) := by unfold fits; infer_instance

def flip (d : Site) : Site := (d.2,d.1)

open Radius in
def covered (d : Site) : Prop :=
  fits d ∨ fits (flip d) ∨ fits (swap d) ∨ fits (flip (swap d)) ∨
    fits (swap (flip d)) ∨ fits (swap (flip (swap d)))

instance (d : Site) : Decidable (covered d) := by unfold covered; infer_instance

private def cell (i j : Fin 7) : Site := ((i.val : ℤ)-3,(j.val : ℤ)-3)

theorem cover {d : Site} (ne : d ≠ 0) (h : Flat.radius d ≤ 3) : covered d := by
  have table : ∀ i j : Fin 7, let p := cell i j
      p ≠ 0 → Flat.radius p ≤ 3 → covered p := by decide +kernel
  obtain ⟨i,j⟩ := d
  have r := h
  simp only [Flat.radius, max_le_iff] at r
  let a : Fin 7 := ⟨(i+3).toNat, by omega⟩
  let b : Fin 7 := ⟨(j+3).toNat, by omega⟩
  have e : (i,j) = cell a b := by simp only [cell, a, b, Prod.mk.injEq]; omega
  rw [e] at ne h ⊢
  exact table a b ne h

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

def Normalized := ∃ d ∈ forms, d ∈ periods H x y

structure Obstruction (d : Site) : Prop where
  gen : Subgroup.closure ({x,y} : Set G) = ⊤
  proper : Proper H x y
  missing : ¬Dyadic (Edge H x y)
  rel : d ∈ periods H x y

variable {H x y} {d : Site}

theorem Obstruction.exchange (o : Obstruction H x y d) : Obstruction H y x (flip d) where
  gen := by rw [Set.pair_comm]; exact o.gen
  proper a := ⟨(o.proper a).2.1, (o.proper a).1, (o.proper a).2.2.symm⟩
  missing := by
    intro h
    apply o.missing
    apply h.map id Function.injective_id
    rintro ⟨_ | _,a⟩ ⟨_ | _,b⟩ <;> simp [Edge, or_comm]
  rel := by
    change marked y x (flip d) ∈ stabilizerImage H
    rw [show marked y x (flip d) = marked x y d from mul_comm _ _]
    exact o.rel

theorem Obstruction.rebase (o : Obstruction H x y d) :
    Obstruction H x⁻¹ (y*x⁻¹) (Radius.swap d) where
  gen := by
    let S := Subgroup.closure ({x⁻¹,y*x⁻¹} : Set G)
    have a : x ∈ S := S.inv_mem_iff.mp (Subgroup.subset_closure (by simp))
    have b : y*x⁻¹ ∈ S := Subgroup.subset_closure (by simp)
    have c : y ∈ S := by simpa using S.mul_mem b a
    apply top_unique
    rw [← o.gen]
    apply (Subgroup.closure_le S).mpr
    rintro _ (rfl | h)
    · exact a
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact c
  proper a := by
    have left : move H x (move H x⁻¹ a) = a := by simpa using Radius.move_back H x⁻¹ a
    have right : move H x (move H (y*x⁻¹) a) = move H y a := by
      refine Quotient.inductionOn a ?_
      intro g
      change coset H (g*(y*x⁻¹)*x) = coset H (g*y)
      rw [← mul_assoc, inv_mul_cancel_right]
    obtain ⟨n,m,k⟩ := o.proper a
    refine ⟨fun e => n.symm ?_, fun e => k ?_, fun e => m ?_⟩
    · exact (congrArg (move H x) e).trans left
    · exact (congrArg (move H x) e).trans right
    · exact left.symm.trans ((congrArg (move H x) e).trans right)
  missing h := o.missing (Radius.transfer H x y h)
  rel := by
    change marked x⁻¹ (y*x⁻¹) (Radius.swap d) ∈ stabilizerImage H
    rw [Radius.transport, show Radius.swap (Radius.swap d) = d by
      ext <;> simp [Radius.swap]]
    exact o.rel

theorem reduce (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (pr : Proper H x y)
    (short : ¬Flat.free (periods H x y) 3)
    (solve : ∀ a b, Subgroup.closure ({a,b} : Set G) = ⊤ → Proper H a b →
      Normalized H a b → Dyadic (Edge H a b)) : Dyadic (Edge H x y) := by
  by_contra hn
  unfold Flat.free at short
  push Not at short
  obtain ⟨p,hp,hr,ne⟩ := short
  have o : Obstruction H x y p := ⟨gen,pr,hn,hp⟩
  have use {a b : G} {t : Site} (z : Obstruction H a b t) (f : fits t) : False := by
    apply z.missing (solve a b z.gen z.proper ?_)
    exact f.elim (fun h => ⟨_,h,z.rel⟩) (fun h => ⟨_,h,(periods H a b).neg_mem z.rel⟩)
  rcases cover ne hr with h|h|h|h|h|h
  · exact use o h
  · exact use o.exchange h
  · exact use o.rebase h
  · exact use o.rebase.exchange h
  · exact use o.exchange.rebase h
  · exact use o.rebase.exchange.rebase h

end SchreierDipole.Palette
