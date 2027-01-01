import MathProofs.HasseJump.BagLeafBudget

/-! # The finite leaf catalogue

Distribute a group budget between the two children. Check masks and
pruning at every fork. The outer filter asks for exactly the boundary
of the leaf. Pair each surviving shape with its accepted profiles.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k d j : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {s t : Target n} {q : Shape n}

namespace Shape

def pool (A : Area n) : ℕ → ℕ → Finset (Shape n)
  | 0, _ | _+1, 0 => {.pad}
  | fuel+1, d+1 =>
    let forks := (range (d+1)).biUnion fun i =>
      let L := pool A fuel i
      let R := pool A fuel (d-i)
      A.powerset.biUnion fun C =>
        L.biUnion fun l => (R.image (Shape.fork C l)).filter fun p => p.clean = true
    insert .pad (A.powerset.image Shape.tip ∪ forks)

theorem pool_complete (sub : q.names ⊆ A) (ok : q.clean = true)
    (size : q.groups ≤ d) (fuel : d ≤ j) : q ∈ pool A j d := by
  induction q generalizing d j with
  | pad => cases j <;> cases d <;> simp [pool]
  | tip C =>
    rw [groups] at size
    cases j with
    | zero => omega
    | succ j =>
      cases d with
      | zero => omega
      | succ d =>
        rw [pool]
        exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨C,mem_powerset.mpr sub,rfl⟩))
  | fork C l r il ir =>
    rw [groups] at size
    cases j with
    | zero => omega
    | succ j =>
      cases d with
      | zero => omega
      | succ d =>
        have subC : C ⊆ A := fun _ m => sub (mem_union_left _ m)
        have subL : l.names ⊆ A := fun _ m => sub (mem_union_right _ (mem_union_left _ m))
        have subR : r.names ⊆ A := fun _ m => sub (mem_union_right _ (mem_union_right _ m))
        have sides : l.clean = true ∧ r.clean = true := by
          simp only [clean,Bool.and_eq_true] at ok
          exact ok.1.1.1
        have ml := il (j := j) subL sides.1 le_rfl (by omega)
        have mr := ir (d := d-l.groups) (j := j) subR sides.2 (by omega) (by omega)
        rw [pool]
        exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
          ⟨l.groups,mem_range.mpr (by omega),mem_biUnion.mpr
            ⟨C,mem_powerset.mpr subC,mem_biUnion.mpr
              ⟨l,ml,mem_filter.mpr ⟨mem_image.mpr ⟨r,mr,rfl⟩,ok⟩⟩⟩⟩))

def shapes (A : Area n) :=
  (pool A (budget A) (budget A)).filter fun p => p ≠ .pad ∧ p.names = A ∧ p.clean = true

theorem mem_shapes :
    q ∈ shapes A ↔ q ≠ .pad ∧ q.names = A ∧ q.clean = true := by
  rw [shapes,mem_filter]
  exact ⟨And.right,fun h => ⟨pool_complete h.2.1.le h.2.2
    (groups_budget h.2.2 h.2.1.le) le_rfl,h⟩⟩

end Shape

def catalogue (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) :=
  (Shape.shapes A).biUnion fun p => (accepted G U A k p).image (Prod.mk p)

theorem mem_catalogue :
    (q,s) ∈ catalogue G U A k ↔ q ∈ Shape.shapes A ∧ s ∈ accepted G U A k q := by
  simp [catalogue]

theorem catalogue_sound (sym : ∀ x y, G x y = G y x) (m : (q,s) ∈ catalogue G U A k) :
    q ≠ .pad ∧ q.names = A ∧ q.clean = true ∧ Labels k true q s ∧
      ∃ b g, Raises (actual A b) s ∧ Grafts A k b g ∧
        g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g := by
  obtain ⟨shape,a⟩ := mem_catalogue.mp m
  obtain ⟨ne,eq,ok⟩ := Shape.mem_shapes.mp shape
  exact ⟨ne,eq,ok,(mem_accepted sym).mp a⟩

theorem catalogue_complete (sym : ∀ x y, G x y = G y x)
    (ne : q ≠ .pad) (eq : q.names = A) (ok : q.clean = true)
    (h : Labels k false q s) (m : B ∈ roots G U A k s) :
    ∃ t, (q,t) ∈ catalogue G U A k ∧ Raises t s ∧ roots G U A k t = roots G U A k s := by
  obtain ⟨t,p,le,e⟩ := h.recover sym m
  exact ⟨t,mem_catalogue.mpr ⟨Shape.mem_shapes.mpr ⟨ne,eq,ok⟩,p⟩,le,e⟩

end HasseJump.Frontier.Detour.Leaf
