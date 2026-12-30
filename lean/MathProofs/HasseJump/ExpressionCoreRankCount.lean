import MathProofs.HasseJump.ExpressionCoreRankBoundary

/-! # Counting low-rank sides on a connected Hasse graph

Allow a bound on the actual two-step sets. Even high-degree vertices
are allowed when the bound on these sets is logarithmic in the order.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Profiles (target)

def Radius (p : Poset) (m : ℕ) :=
  ∀ v, (vicinity (target false p) v).card ≤ m

def Degree (p : Poset) (D : ℕ) :=
  ∀ v, (neighbors (target false p) v).card ≤ D

variable {p : Poset} {m D : ℕ}

theorem Degree.radius (h : Degree p D) : Radius p (D*(D+1)) :=
  vicinity_size _ D h

private theorem pad (r : Fin p.code.N) {j : ℕ} {T : Finset (Fin p.code.N)}
    (le : T.card ≤ j) : ∃ f : Fin j → Fin p.code.N, T ⊆ univ.image f := by
  have size : Fintype.card ↥T ≤ Fintype.card (Fin j) := by
    rwa [Fintype.card_coe,Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  refine ⟨Function.extend e Subtype.val (fun _ => r),fun x hx =>
    mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,?_⟩⟩
  exact e.injective.extend_apply _ _ _

private theorem count_one (con : Connected p) (r : Fin p.code.N)
    (R : Finset (Fin p.code.N)) (F : Finset (Finset (Fin p.code.N)))
    (fixed : ∀ S ∈ F, Confined (target false p) S R) :
    F.card ≤ 2^(R.card+1) := by
  let U := insert r R
  refine le_trans (b := U.powerset.card) ?_ ?_
  · apply card_le_card_of_injOn (fun S => U ∩ S) (fun _ _ => mem_powerset.mpr inter_subset_left)
    intro A ha B hb e
    have agree (x) (hx : x ∈ U) : x ∈ A ↔ x ∈ B := by
      simpa only [mem_inter,hx,true_and] using Iff.of_eq (congrArg (fun W => x ∈ W) e)
    exact confined_eq con (fixed _ ha) (fixed _ hb)
      (fun x m => agree x (mem_insert_of_mem m)) ⟨r,agree r (mem_insert_self _ _)⟩
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (card_insert_le _ _)

/-- The power of n is the rank threshold. The degree affects only
the coefficient when the threshold is fixed. -/
theorem mass_bound (con : Connected p) (h : Radius p m) (j : ℕ) :
    mass p j ≤ (p.code.N+1)^j * 2^(j*m+1) := by
  classical
  by_cases nonempty : 0 < p.code.N
  · let r : Fin p.code.N := ⟨0,nonempty⟩
    let area (f : Fin j → Fin p.code.N) := zone (target false p) (univ.image f)
    let bucket (f : Fin j → Fin p.code.N) :=
      (sides p j ∅ ∅).filter fun S => Confined (target false p) S (area f)
    have bound (f : Fin j → Fin p.code.N) : (bucket f).card ≤ 2^(j*m+1) := by
      have size : (area f).card ≤ j*m := by
        have len : (univ.image f).card ≤ j :=
          card_image_le.trans (by rw [card_univ,Fintype.card_fin])
        exact (card_biUnion_le_card_mul _ _ m (fun x _ => h x)).trans (Nat.mul_le_mul_right _ len)
      exact (count_one con r (area f) (bucket f) (fun _ a => (mem_filter.mp a).2)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ size))
    have sub : sides p j ∅ ∅ ⊆ univ.biUnion bucket := by
      intro S mS
      obtain ⟨T,eq,c⟩ := cover (target false p) (fun _ _ e => Or.symm e) S
      obtain ⟨f,inc⟩ := pad r (eq.le.trans (mem_sides.mp mS).2)
      have grow : zone (target false p) T ⊆ area f := by
        intro x hx
        obtain ⟨v,mv,mx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨v,inc mv,mx⟩
      exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mS,fun x hx y hy e =>
        ⟨grow (c x hx y hy e).1,grow (c x hx y hy e).2⟩⟩⟩
    refine (card_le_card sub).trans
      ((card_biUnion_le_card_mul _ _ _ (fun f _ => bound f)).trans ?_)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have zero := Nat.eq_zero_of_not_pos nonempty
  refine (mass_le p j).trans ?_
  rw [zero,pow_zero]
  exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide))

theorem degree_bound (con : Connected p) (h : Degree p D) (j : ℕ) :
    mass p j ≤ (p.code.N+1)^j * 2^(j*(D*(D+1))+1) :=
  mass_bound con h.radius j

end HasseJump.Clique.Search.Cores.Traces
