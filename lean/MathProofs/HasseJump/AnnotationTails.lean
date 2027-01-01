import MathProofs.HasseJump.AnnotationWords

/-! # Counting selected pairs by the outgoing flags on leaves

A flag contributes at the leaf, even if it is consumed at a later fork.
Each partial sum counts the tails of the global selection in that subtree.
-/

namespace HasseJump.Clique.Verifier
open Term Finset

namespace Script

def tails {K : Type} : {X : Type} → Script K X → ℕ
  | _, .empty => 0
  | _, .leaf i => i.2.2.toNat
  | _, .unary _ _ s => tails s
  | _, .fork _ _ l r => tails l + tails r

end Script

variable {V K X : Type} [DecidableEq V] [DecidableEq K]
  {ks : List K} {t : Term V K} {w : List Bool} {f : X → V} {s : Script K X}

theorem Spells.tails_le (parse : Spells ks t w X f s) (valid : t.Valid) :
    Script.tails s ≤ t.verts.card := by
  induction parse with
  | empty i => exact Nat.zero_le _
  | leaf v i a b =>
    rw [verts,card_singleton]
    exact Bool.toNat_le b
  | paint _ _ _ ih => exact ih valid
  | link _ _ _ ih => exact ih valid.1
  | fork _ _ _ _ il ir =>
    rw [verts,card_union_of_disjoint (disjoint_left.mpr (fun x => valid.2.2 x))]
    exact Nat.add_le_add (il valid.1) (ir valid.2.1)

variable [Fintype V]

omit [DecidableEq K] in
private theorem leaf_tails {S : V → V → Bool} (v : V) (i : K) (b : Bool)
    (no : ¬ S v v = true) (flag : b = true ↔ v ∈ ports (.leaf v i) S true) :
    b.toNat = (({v} : Finset V) ∩ tailsOf S).card := by
  have bit : b = true ↔ v ∈ tailsOf S := by
    rw [flag,mem_tailsOf]
    constructor
    · intro h
      obtain ⟨_,y,_,e⟩ := mem_filter.mp h
      exact ⟨y,e⟩
    · rintro ⟨y,e⟩
      refine mem_filter.mpr ⟨mem_singleton_self _,y,?_,e⟩
      intro h
      have eq : y = v := mem_singleton.mp h
      subst y
      exact no e
  by_cases h : b = true
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr (bit.mp h)),card_singleton,h,Bool.toNat_true]
  · have dis : Disjoint ({v} : Finset V) (tailsOf S) := by
      refine disjoint_left.mpr fun x hx hy => h (bit.mpr ?_)
      exact (mem_singleton.mp hx) ▸ hy
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,Bool.eq_false_iff.mpr h,Bool.toNat_false]

omit [DecidableEq K] in
private theorem fork_tails {l r : Term V K} (valid : (fork l r).Valid) (S : V → V → Bool) :
    ((fork l r).verts ∩ tailsOf S).card =
      (l.verts ∩ tailsOf S).card + (r.verts ∩ tailsOf S).card := by
  have d : Disjoint (l.verts ∩ tailsOf S) (r.verts ∩ tailsOf S) :=
    disjoint_left.mpr fun x hx hy => valid.2.2 x (mem_inter.mp hx).1 (mem_inter.mp hy).1
  rw [verts,union_inter_distrib_right,card_union_of_disjoint d]

theorem Spells.tails_inside {S C : V → V → Bool} (parse : Spells ks t w X f s) (valid : t.Valid)
    (ok : Feasible C S) (inside : Inside S f (Script.graph s))
    (flags : Boundary S t f (Script.graph s)) :
    Script.tails s = (t.verts ∩ tailsOf S).card := by
  induction parse with
  | empty i => simp [Script.tails,verts]
  | leaf v i a b =>
    exact leaf_tails (S := S) v i b (fun e => (inside () ()).mpr e) (flags true ())
  | paint i j _ ih =>
    exact ih valid ((unary_inside _ _ (recode i j) (fun _ _ => False) _).mp inside) flags
  | link i j _ ih =>
    exact ih valid.1 ((unary_inside _ _ id (rect true i j) _).mp inside) flags
  | fork p q pl pr il ir =>
    rw [Script.graph] at inside
    have ds := (boundary_fork ok (pl.named valid.1) (pr.named valid.2.1) valid.2.2 inside).mp flags
    have es := (inside_fork _ _).mp inside
    rw [Script.tails,il valid.1 es.1 ds.1,ir valid.2.1 es.2.1 ds.2,fork_tails valid S]

theorem Spells.tails_eq {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] {S : V → V → Bool} (parse : Spells ks t w X f s) (term : t.Presents true D)
    (ok : Feasible (coversB lt) S) (inside : Inside S f (Script.graph s))
    (flags : Boundary S t f (Script.graph s)) :
    Script.tails s = cardRel S := by
  rw [parse.tails_inside term.1 ok inside flags,eq_univ_of_forall term.2.1,univ_inter,
    cardRel_eq_card_tailsOf S ok.2.1]

end HasseJump.Clique.Verifier
