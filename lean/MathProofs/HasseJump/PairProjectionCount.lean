import MathProofs.HasseJump.Counting

/-! # Lifting a generating relation

A cross edge can be a shortcut. It need not be a cover, and some
comparisons in the closure can be absent from the cross edges.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V]
  {R S : V → V → Prop} [DecidableRel R] [IsStrictOrder V S]

theorem generators (eq : ∀ x y, S x y ↔ TransGen R x y) :
    extCount R univ = extCount S univ := by
  have : Std.Irrefl R := ⟨fun x e => irrefl_of S x ((eq x x).mpr (.single e))⟩
  let E : {f : V → ℕ // Dense (Fintype.card V) f ∧ ∀ i j, R i j → f i < f j} ≃
      {f : V → ℕ // Dense (Fintype.card V) f ∧ ∀ i j, S i j → f i < f j} :=
    ⟨fun f => ⟨f.val,f.property.1,by
      intro a b h
      have path := (eq a b).mp h
      clear h
      induction path with
      | single e => exact f.property.2 _ _ e
      | tail _ e ih => exact lt_trans ih (f.property.2 _ _ e)⟩,
      fun f => ⟨f.val,f.property.1,fun a b e => f.property.2 a b ((eq a b).mpr (.single e))⟩,
      fun _ => rfl,fun _ => rfl⟩
  have same := Fintype.card_congr E
  rw [card_extPos,card_extPos] at same
  exact same

theorem lift_count (eq : ∀ x y, S x y ↔ TransGen R x y) :
    maxBumps (R := LiftRel R) univ = Fintype.card V ∧
    minJumpCount (R := LiftRel R) univ = extCount S univ := by
  have irr : ∀ x, ¬ R x x := fun x e => irrefl_of S x ((eq x x).mpr (.single e))
  have : Std.Irrefl R := ⟨irr⟩
  have hn : 2 * Fintype.card V = Fintype.card (Node V) := by
    show 2 * Fintype.card V = Fintype.card (V × Bool)
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  have e := orderEquiv R irr (predRank S)
    (fun h => predRank_strict ((eq _ _).mpr (.single h))) (Fintype.card V)
  have hc := @Fintype.card_congr _ _ _
    (bumpPosFintype (LiftRel R) _ hn (Fintype.card V)) e
  have exactSize : ((exts (LiftRel R) univ).filter fun w =>
      bumps (LiftRel R) w = Fintype.card V).card = extCount S univ := by
    rw [card_exts_bumps (LiftRel R) hn,← hc,card_extPos,generators eq]
  have best : maxBumps (R := LiftRel R) univ = Fintype.card V := by
    refine le_antisymm (maxBumps_le fun w hw => ?_) ?_
    · rw [bumps_eq_card (mem_exts.mp hw).1 fun x => ((mem_exts.mp hw).2.1 x).2 (mem_univ x)]
      exact bumpBound _ _
    · obtain ⟨w,hw⟩ := card_pos.mp ((extCount_pos (lt := S) univ).trans_eq exactSize.symm)
      obtain ⟨ext,top⟩ := mem_filter.mp hw
      exact top.ge.trans (bumps_le_maxBumps ext)
  exact ⟨best,by rw [minJumpCount,minJumpExts,best]; exact exactSize⟩

theorem consecutive (eq : ∀ x y, S x y ↔ TransGen R x y) {w : List (Node V)}
    (opt : w ∈ minJumpExts (R := LiftRel R) univ) (v : V) :
    nextOf w (v,false) = some (v,true) := by
  have he := mem_exts.mp (mem_minJumpExts.mp opt).1
  have all : ∀ x : Node V, x ∈ w := fun x => (he.2.1 x).mpr (mem_univ _)
  have hb : (bumpSet (LiftRel R) (posUnder w)).card = Fintype.card V := by
    rw [← bumps_eq_card he.1 all,(mem_minJumpExts.mp opt).2,(lift_count eq).1]
  have pack := packedOfMaxOrder R S (fun h => (eq _ _).mpr (.single h))
    (posUnder w) (posUnder_injective_of_mem all) hb
  exact (nextOf_eq_some_iff he.1).mpr ⟨all _,all _,pack v⟩

end HasseJump.PairProjection
