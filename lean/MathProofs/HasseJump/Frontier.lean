import MathProofs.HasseJump.Treewidth

/-! # Width certificates using only the ancestor matrix

Row x retains x and the strict ancestors incident to the subtree at x.
The graph need not be symmetric. -/

namespace HasseJump.Frontier
open Finset HasseTreedepth

variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]
  (r : V → V → Bool) (t : ℕ)

def bag (x : V) : Finset V :=
  univ.filter fun y => r x y ∧ (x = y ∨ ∃ z, r z x ∧ (G z y ∨ G y z))

theorem mem (x y : V) :
    y ∈ bag G r x ↔ r x y ∧ (x = y ∨ ∃ z, r z x ∧ (G z y ∨ G y z)) := by
  simp [bag]

def Valid : Prop :=
  (∀ x, r x x) ∧
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, r x y → r y x → x = y) ∧
  (∀ x y z, r x y → r x z → r y z ∨ r z y) ∧
  (∀ x y, G x y → r x y ∨ r y x) ∧
  ∀ x, (bag G r x).card ≤ t + 1

instance : Decidable (Valid G r t) := by unfold Valid; infer_instance

theorem sound (h : Valid G r t) :
    ∃ D : Decomposition G t, ∃ e : V ≃ D.Node, (∀ x, D.home x = e x) ∧
      (∀ x, D.bag (e x) = bag G r x) ∧
      ∀ x y, Anc D.forest.parent (e x) (e y) ↔ r x y := by
  obtain ⟨re,tr,anti,lin,edges,small⟩ := h
  obtain ⟨F,hF⟩ := forest_of_order (G := fun _ _ => False) (d := Fintype.card V)
    (fun x y => r x y) re (fun {_ _ _} => tr _ _ _) (fun {_ _} => anti _ _)
    (fun {_ _ _} => lin _ _ _) (fun _ _ h => h.elim) (fun _ s _ => card_le_univ s)
  have self (x) : x ∈ bag G r x := (mem _ _ _ _).mpr ⟨re x, .inl rfl⟩
  refine ⟨⟨V, inferInstance, _, F, bag G r, small, id, self,
    fun i x hx => (hF _ _).mpr ((mem _ _ _ _).mp hx).1, ?_, ?_⟩,
    Equiv.refl V, fun _ => rfl, fun _ => rfl, hF⟩
  · intro i j x hx hij hjx
    have a := (hF _ _).mp hij
    have b : r j x := (hF _ _).mp hjx
    refine (mem _ _ _ _).mpr ⟨b, ?_⟩
    rcases ((mem _ _ _ _).mp hx).2 with rfl | ⟨z,hz,he⟩
    · exact .inl (anti _ _ b a)
    · exact .inr ⟨z,tr _ _ _ hz a,he⟩
  · intro x y hxy
    rcases edges x y hxy with h | h
    · exact ⟨x,self x,(mem _ _ _ _).mpr ⟨h,.inr ⟨x,re x,.inl hxy⟩⟩⟩
    · exact ⟨y,(mem _ _ _ _).mpr ⟨h,.inr ⟨y,re y,.inr hxy⟩⟩,self y⟩

theorem complete (D : Decomposition G t) : ∃ a, Valid G a t := by
  classical
  obtain ⟨F,hF⟩ := forest_of_index D (Fintype.equivFin V).toEmbedding
  let a := fun x y => decide (Anc F.parent x y)
  have eq (x y) : a x y ↔ Anc F.parent x y := by simp [a]
  have up {x y} (h : a x y) := ((hF x y).mp ((eq x y).mp h)).1
  refine ⟨a,fun x => (eq _ _).mpr .refl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h k
    exact (eq _ _).mpr (((eq _ _).mp h).trans ((eq _ _).mp k))
  · intro x y h k
    rcases ancestor_depth F ((eq _ _).mp h) with e | l
    · exact e
    rcases ancestor_depth F ((eq _ _).mp k) with e | m
    · exact e.symm
    · omega
  · intro x y z h k
    exact (common_path ((eq _ _).mp h) ((eq _ _).mp k)).imp (eq _ _).mpr (eq _ _).mpr
  · intro x y h
    exact (F.comparable _ _ h).imp (eq _ _).mpr (eq _ _).mpr
  · intro x
    refine (card_le_card ?_).trans (D.small (D.home x))
    intro y hy
    obtain ⟨h,he⟩ := (mem _ _ _ _).mp hy
    rcases he with rfl | ⟨z,hz,hzy⟩
    · exact D.occurs _
    have both : ∃ i, z ∈ D.bag i ∧ y ∈ D.bag i := by
      rcases hzy with g | g
      · exact D.edge _ _ g
      · obtain ⟨i,u,v⟩ := D.edge _ _ g
        exact ⟨i,v,u⟩
    obtain ⟨i,u,v⟩ := both
    exact D.connected _ _ _ v ((D.above _ _ u).trans (up hz)) (up h)

end HasseJump.Frontier
