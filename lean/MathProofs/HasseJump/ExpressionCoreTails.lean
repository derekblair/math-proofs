import MathProofs.HasseJump.ExpressionCoreExtension

/-! # Exact synthesis on every numbering of the pentagon with a chain above it

The witnesses in the definition of the family are not machine inputs.
In the template leaf order every forward pair at distance at least
three is comparable. The extension computed from the actual input
therefore suffices for window search.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Profiles (width target)
open Saturated.Pentagon (tail Segment start_order edge_iff three)

def Renaming (q p : Poset) (f : Fin q.code.N ≃ Fin p.code.N) :=
  ∀ x y, p.code.rel (f x) (f y) ↔ q.code.rel x y

variable {q p : Poset} {f : Fin q.code.N ≃ Fin p.code.N}

theorem same_edges (iso : Renaming q p f) (d : Bool) (x y : Fin q.code.N) :
    target d p (f x) (f y) ↔ target d q x y := by
  have edge (a b : Fin q.code.N) :
      Covers p.code.rel (f a) (f b) ↔ Covers q.code.rel a b := by
    refine ⟨fun h => ⟨(iso a b).mp h.1,fun z l r =>
      h.2 (f z) ((iso a z).mpr l) ((iso z b).mpr r)⟩,?_⟩
    rintro ⟨ab,no⟩
    refine ⟨(iso a b).mpr ab,fun z l r => ?_⟩
    obtain ⟨w,rfl⟩ := f.surjective z
    exact no w ((iso a w).mp l) ((iso w b).mp r)
  cases d
  · exact or_congr (edge x y) (edge y x)
  · exact edge x y

theorem same_width (iso : Renaming q p f) (d : Bool) : width d p = width d q := by
  have eq (j : ℕ) : width d p ≤ j ↔ width d q ≤ j :=
    ((Profiles.original_spec d p).2.1 j).symm.trans
      ((Profiles.admits_iff (d := d) f.surjective (same_edges iso d)).trans
        ((Profiles.original_spec d q).2.1 j))
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

private theorem rename_leaves {m n k : ℕ} (f : Fin m → Fin n) (u : ℕ → ℕ)
    (eq : ∀ x, u x.val = (f x).val) (t : Term (Fin m) (Fin k)) :
    Coded.leaves (named (Parts.move f t)) = (Coded.leaves (named t)).map u := by
  induction t <;> simp_all [Parts.move,named,encode,Coded.leaves]

theorem transport {k r : ℕ} (iso : Renaming q p f) {d : Bool}
    {t : Term (Fin q.code.N) (Fin k)} (pres : t.Presents d (target d q))
    (names : Coded.leaves (named t) = List.range q.code.N)
    (ord : ∀ x y : Fin q.code.N, x.val + r < y.val → q.code.rel x y) :
    ∃ v : Term (Fin p.code.N) (Fin k), v.Presents d (target d p) ∧
      Forward p (Coded.leaves (named v)) r := by
  let v := Parts.move f t
  have ok : v.Presents d (target d p) := by
    refine ⟨Parts.move_valid f.injective pres.1,?_,?_⟩
    · intro x
      obtain ⟨z,rfl⟩ := f.surjective x
      exact (Parts.move_mem f.injective t z).mpr (pres.2.1 _)
    · intro x y
      obtain ⟨a,rfl⟩ := f.surjective x
      obtain ⟨b,rfl⟩ := f.surjective y
      exact (Parts.move_edge f.injective d t a b).trans
        ((pres.2.2 a b).trans (same_edges iso d a b).symm)
  let u := fun i : ℕ => if h : i < q.code.N then (f ⟨i,h⟩).val else 0
  have eq (x : Fin q.code.N) : u x.val = (f x).val := dite_eq_left x.isLt
  have leaves : Coded.leaves (named v) = (List.range q.code.N).map u := by
    rw [← names]
    exact rename_leaves f u eq t
  have pos (x : Fin q.code.N) : (Coded.leaves (named v)).idxOf (f x).val = x.val := by
    have nd := (Exterior.leaf_perm ok).nodup_iff.mpr List.nodup_range
    rw [leaves] at nd ⊢
    have lt : x.val < ((List.range q.code.N).map u).length := by
      rw [List.length_map,List.length_range]
      exact x.isLt
    have h := nd.idxOf_getElem _ lt
    rwa [List.getElem_map,List.getElem_range,eq] at h
  refine ⟨v,ok,?_⟩
  intro a b h
  obtain ⟨x,rfl⟩ := f.surjective a
  obtain ⟨y,rfl⟩ := f.surjective b
  rw [pos,pos] at h
  exact (iso x y).mpr (ord x y h)

private theorem natural_segment {N : ℕ} (j : ℕ) (le : j+5 ≤ N) :
    ∃ t : Term (Fin N) (Fin 3), Segment (j+5) t ∧ Coded.leaves (named t) = List.range (j+5) := by
  induction j with
  | zero => exact start_order le
  | succ j ih =>
    obtain ⟨t,h,e⟩ := ih (by omega)
    obtain ⟨v,ok,eq⟩ := h.step_order (by omega) (by omega)
    rw [show j.succ+5 = j+5+1 by omega]
    exact ⟨v,ok,by rw [eq,e]; exact List.range_succ.symm⟩

def Tails (p : Poset) := ∃ j, ∃ f : Fin (tail j).code.N ≃ Fin p.code.N, Renaming (tail j) p f

theorem tails_forward (d : Bool) (e : ℕ) (h : Tails p) :
    width d p = 3 ∧ ForwardFamily d e p := by
  obtain ⟨j,g,iso⟩ := h
  have size := (same_width iso d).trans (three j d)
  obtain ⟨t,seg,names⟩ := natural_segment j le_rfl
  have full (x) := (seg.mem x).mpr x.isLt
  have dir : t.Presents true (Covers (tail j).code.rel) :=
    ⟨seg.valid,full,fun x y => (seg.graph x (full x) y (full y)).trans (edge_iff j x y).symm⟩
  have pres : t.Presents d (target d (tail j)) := by
    cases d
    · exact Flat.forget dir
    · exact dir
  obtain ⟨v,ok,ord⟩ := transport (r := 2) iso pres names (by
    intro x y lt
    apply (Saturated.Pentagon.rel j x y).mpr
    unfold Saturated.Pentagon.less
    omega)
  refine ⟨size,?_⟩
  rw [ForwardFamily,size]
  exact ⟨v,ok,2,ord,(show 2^(2+2) ≤ (2 : ℕ)^(3*3) by decide).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))⟩

theorem tails_exact (d : Bool) (e : ℕ) (h : Tails p) :
    (combined d e extension p).1 = 3 ∧
      LocalSupports.PresentsAt d p (combined d e extension p) 3 := by
  obtain ⟨eq,ok⟩ := tails_forward d e h
  have hit := (combined_exact d e extension p (forward_case ok)).trans eq
  have pres := (combined_spec d e extension p).2.2
  rw [hit] at pres
  exact ⟨hit,pres⟩

/-- Components can interleave arbitrarily. The promise is on the
quotient of each component that missed its own quick test. -/
def Mixed (d : Bool) (e : ℕ) (p : Poset) :=
  ∀ i < p.code.N, let z := Parts.part p i
    LocalSupports.ready d z = true ∨ ForwardFamily d e (Profiles.quotient z)

theorem mixed_case {d : Bool} {e : ℕ} (h : Mixed d e p) : ExactCase d e extension p := by
  refine .inr (.inr (local_sufficient d e extension p ?_))
  intro i hi z miss _
  rcases h i hi with fast | near
  · change LocalSupports.ready d z = true at fast
    simp only [refined,refineTest,screen,fast,Bool.true_or] at miss
    contradiction
  · exact .inr ⟨_,(Profiles.width_eq d _).le.trans (Parts.width_part p i d),forward_around near⟩

theorem mixed_tails (d : Bool) (e : ℕ)
    (h : ∀ i < p.code.N, let z := Parts.part p i
      LocalSupports.ready d z = true ∨ Tails (Profiles.quotient z)) :
    (combined d e extension p).1 = width d p := by
  apply combined_exact d e extension p
  apply mixed_case
  exact fun i hi => (h i hi).imp_right fun t => (tails_forward d e t).2

theorem mixed_exact (M : CostModel) (d : Bool) (e : ℕ) :
    Exterior.Tapes M d (Mixed d e) id ∧ Exterior.Orders M d (Mixed d e) id := by
  have hit : Exterior.Tapes M d (Mixed d e) id := by
    refine ⟨combined d e extension,restrict_fast (combined_time d e extension
      (extension_time M d)) (fun _ _ => trivial),?_⟩
    exact fun z hz => ⟨_,(combined_exact d e extension z (mixed_case hz)).le,
      (combined_spec d e extension z).2.2⟩
  exact ⟨hit,hit.orders⟩

end HasseJump.Clique.Search.Cores
