import MathProofs.HasseJump.ExpressionCutPlan

/-! # Assigning the sibling palettes without a third bank

Give each child row a distinct temporary colour. For each requested
output choose one temporary colour to retain. A permutation turns all
retained colours into the requested names before the children are built.
This leaves one idempotent paint map after the cross links.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset

variable {V K : Type} [DecidableEq K]

theorem align (S : Finset V) (raw goal : V → K)
    (h : ∀ x ∈ S, ∀ y ∈ S, raw x = raw y → goal x = goal y) :
    ∃ (σ : Equiv.Perm K) (f : K → K), (∀ i, f (f i) = f i) ∧
      ∀ x ∈ S, f (σ (raw x)) = goal x := by
  classical
  let used := S.image goal
  have exists_rep (i : ↥used) : ∃ x ∈ S, goal x = i.val := mem_image.mp i.property
  choose rep inside name using exists_rep
  let old (i : ↥used) := raw (rep i)
  have inj : Function.Injective old := by
    intro i j e
    exact Subtype.ext ((name i).symm.trans
      ((h _ (inside i) _ (inside j) e).trans (name j)))
  obtain ⟨σ,fixed⟩ := Equiv.Perm.exists_extending_pair old
    (fun i : ↥used => i.val) inj Subtype.val_injective
  let f (u : K) :=
    if p : ∃ x ∈ S, σ (raw x) = u then goal p.choose else u
  have send (x) (hx : x ∈ S) : f (σ (raw x)) = goal x := by
    have p : ∃ y ∈ S, σ (raw y) = σ (raw x) := ⟨x,hx,rfl⟩
    dsimp only [f]
    rw [dif_pos p]
    exact h _ p.choose_spec.1 _ hx (σ.injective p.choose_spec.2)
  have keep (x) (hx : x ∈ S) : f (goal x) = goal x := by
    let i : ↥used := ⟨goal x,mem_image_of_mem _ hx⟩
    exact (congrArg f (fixed i).symm).trans ((send _ (inside i)).trans (name i))
  refine ⟨σ,f,fun u => ?_,send⟩
  by_cases p : ∃ x ∈ S, σ (raw x) = u
  · obtain ⟨x,hx,rfl⟩ := p
    rw [send x hx,keep x hx]
  · have eq : f u = u := by dsimp only [f]; rw [dif_neg p]
    rw [eq,eq]

variable [DecidableEq V] [Fintype V] (G : V → V → Prop) [DecidableRel G]

def Names (S : Finset V) (c : V → K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, c x = c y ↔ row G S x = row G S y

theorem fresh {b m : ℕ} (pos : 0 < b) (S : Finset V) (cap : m + load G S ≤ b) :
    ∃ c : V → Fin b, Names G S c ∧ ∀ x ∈ S, m ≤ (c x).val ∧ (c x).val < m + load G S := by
  let U := S.image (row G S)
  let idx := Fintype.equivFinOfCardEq (show Fintype.card ↥U = load G S by
    simp only [Fintype.card_coe,U,load])
  let label (x : V) (hx : x ∈ S) := idx ⟨row G S x,mem_image_of_mem _ hx⟩
  let c (x : V) : Fin b := if hx : x ∈ S then
    ⟨m + (label x hx).val,(Nat.add_lt_add_left (label x hx).isLt m).trans_le cap⟩
    else ⟨0,pos⟩
  have eq (x) (hx : x ∈ S) : (c x).val = m + (label x hx).val := by simp [c,hx]
  refine ⟨c,fun x hx y hy => ?_,fun x hx => ?_⟩
  · rw [Fin.ext_iff,eq x hx,eq y hy,add_right_inj,← Fin.ext_iff]
    simp only [label,idx.injective.eq_iff,Subtype.ext_iff]
  · rw [eq x hx]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (label x hx).isLt m⟩

theorem siblings {b : ℕ} (pos : 0 < b) {A B : Finset V} (sep : Disjoint A B)
    (cap : load G A + load G B ≤ b) :
    ∃ c : V → Fin b, Names G A c ∧ Names G B c ∧ ∀ x ∈ A, ∀ y ∈ B, c x ≠ c y := by
  obtain ⟨f,left,u⟩ := fresh G (m := 0) pos A (by omega)
  obtain ⟨g,right,v⟩ := fresh G pos B cap
  let c (x) := if x ∈ A then f x else g x
  have a (x) (hx : x ∈ A) : c x = f x := if_pos hx
  have d (x) (hx : x ∈ B) : c x = g x := if_neg (disjoint_left.mp sep.symm hx)
  refine ⟨c,fun x hx y hy => ?_,fun x hx y hy => ?_,fun x hx y hy => ?_⟩
  · rw [a x hx,a y hy]
    exact left x hx y hy
  · rw [d x hx,d y hy]
    exact right x hx y hy
  · rw [a x hx,d y hy]
    have lo := (u x hx).2
    have hi := (v y hy).1
    intro eq
    have := congrArg Fin.val eq
    omega

end HasseJump.Clique.Search.Cuts
