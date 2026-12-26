import MathProofs.HasseStarForest.QueryDepth

namespace HasseStarForest.QueryDepth
open IntervalStarHasse HasseTreedepth Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {r : X → X → Prop} {d : ℕ} (F : ElimForest X r d)

def bag (x : X) : Finset X := univ.filter (Anc F.parent x)

theorem mem_bag (x y : X) : y ∈ bag F x ↔ Anc F.parent x y := by simp [bag]

theorem bag_size (x : X) : (bag F x).card ≤ F.depth x := by
  suffices ∀ n, ∀ u, F.depth u ≤ n → (bag F u).card ≤ n from this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have := F.depth_pos u
    omega
  | succ n ih =>
    intro u hu
    cases hp : F.parent u with
    | none =>
      have sub : bag F u ⊆ {u} := by
        intro z hz
        rcases Relation.ReflTransGen.cases_head ((mem_bag F u z).mp hz) with eq | ⟨v,h,_⟩
        · exact mem_singleton.mpr eq.symm
        · simp [hp] at h
      exact (card_le_card sub).trans (by simp)
    | some v =>
      have sub : bag F u ⊆ insert u (bag F v) := by
        intro z hz
        rcases Relation.ReflTransGen.cases_head ((mem_bag F u z).mp hz) with eq | ⟨w,h,hw⟩
        · exact mem_insert.mpr (.inl eq.symm)
        · have e := Option.some.inj (hp.symm.trans h)
          subst w
          exact mem_insert.mpr (.inr ((mem_bag F v z).mpr hw))
      rw [F.depth_parent u v hp] at hu
      exact (card_le_card sub).trans ((card_insert_le _ _).trans
        (Nat.succ_le_succ (ih v (Nat.le_of_succ_le_succ hu))))

/-- Bags indexed by a rooted forest, with each occurrence connected to the
vertex's own bag through bags containing that vertex. An empty bag can
join the roots. -/
def BagsOfWidth (w : ℕ) (b : X → Finset X) : Prop :=
  (∀ x, x ∈ b x) ∧ (∀ x y, r x y → ∃ z, x ∈ b z ∧ y ∈ b z) ∧
  (∀ x y, y ∈ b x → Relation.ReflTransGen
    (fun a c => F.parent a = some c ∧ y ∈ b a ∧ y ∈ b c) x y) ∧
  ∀ x, (b x).card ≤ w+1

theorem decomposition (w : ℕ) (hw : d ≤ w+1) : BagsOfWidth F w (bag F) := by
  have self (x) : x ∈ bag F x := (mem_bag F x x).mpr .refl
  refine ⟨self, ?_, ?_, fun x => (bag_size F x).trans ((F.depth_le x).trans hw)⟩
  · intro x y h
    rcases F.comparable x y h with a | a
    · exact ⟨x, self x, (mem_bag F x y).mpr a⟩
    · exact ⟨y, (mem_bag F y x).mpr a, self y⟩
  · intro x y h
    rw [mem_bag, Anc] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a c h ac ih =>
      exact ih.head ⟨h, (mem_bag F a y).mpr (ac.head h), (mem_bag F c y).mpr ac⟩

variable {K : ℕ} {E : Type} {P : E → Type} {D : Fin K → Type}
  [Fintype (Node K E P D)]

theorem query_bags (src : E → Fin K) (dst : E → Option (Fin K)) :
    BagsOfWidth (forest (P := P) (D := D) src dst) (K+1) (bag (forest src dst)) :=
  decomposition _ _ le_rfl

end
end HasseStarForest.QueryDepth
