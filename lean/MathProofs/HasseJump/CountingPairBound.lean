import MathProofs.HasseJump.AnchorFour

/-! # A sharp upper bound for the private-pair promise

The input need not be the output of the reduction. Every optimal
extension satisfying KnownPairs gives a distinct order on the pairs.
The empty order contributes one permutation.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Finset
open AnchorOrder (Four fours countFour)

theorem even_size (P : PosetCode) (hP : P.IsPoset) (h : KnownPairs P) :
    2 * (P.N / 2) = P.N := by
  have : IsStrictOrder _ P.rel := hP
  obtain ⟨w,hw,best⟩ := maxBumps_mem (exts_nonempty (lt := P.rel))
  by_contra ne
  let i : Fin P.N := ⟨2 * (P.N / 2),by omega⟩
  obtain ⟨j,hj,_,_⟩ := h w (mem_minJumpExts.mpr ⟨hw,best⟩) i
    (by change (2 * (P.N / 2)) % 2 = 0; omega)
  change j.val = 2 * (P.N / 2) + 1 at hj
  omega

private theorem packed_bound {n : ℕ} (P : PosetCode) (hP : P.IsPoset)
    (h : KnownPairs P) (hn : 2*n = P.N) :
    minJumpCountCode P ≤ n.factorial := by
  classical
  have : Std.Irrefl P.rel := ⟨hP.irrefl⟩
  let A : PosetCode := ⟨n,fun _ _ => false⟩
  let e : Node (Fin n) ≃ Fin P.N := (copyE A).trans (finCongr hn)
  let W := minJumpExts (R := P.rel) univ
  let pos := fun (w : ↥W) (v : Node (Fin n)) => posUnder w.val (e v)
  have dense (w : ↥W) : Dense (2*n) (pos w) := by
    have d : Dense (2*n) (posUnder w.val) := by
      simpa only [hn,Fintype.card_fin] using
        (pos_of_mem_exts (mem_minJumpExts.mp w.property).1).1
    refine ⟨d.1.comp e.injective,?_,fun v => d.2.2 (e v)⟩
    intro k hk
    obtain ⟨i,hi⟩ := d.2.1 k hk
    obtain ⟨v,rfl⟩ := e.surjective i
    exact ⟨v,hi⟩
  have packed (w : ↥W) : Packed (pos w) := by
    intro v
    have even : (e (v,false)).val % 2 = 0 := by
      change (2*v.val+0) % 2 = 0
      omega
    obtain ⟨j,hj,_,next⟩ := h w.val w.property _ even
    have eq : j = e (v,true) := Fin.ext hj
    rw [eq] at next
    have nd := (mem_exts.mp (mem_minJumpExts.mp w.property).1).1
    exact ((nextOf_eq_some_iff nd).mp next).2.2
  let R := fun _ _ : Fin n => False
  have : Std.Irrefl R := ⟨fun _ a => a⟩
  let short := fun w v => pos w (v,false) / 2
  let contract : ↥W → {f : Fin n → ℕ // Dense (Fintype.card (Fin n)) f ∧
      ∀ i j, R i j → f i < f j} := fun w =>
    ⟨short w,by rw [Fintype.card_fin]; exact collapseDense n _ (dense w) (packed w),
      fun _ _ a => False.elim a⟩
  have back (w : ↥W) : expandPair (short w) = pos w :=
    densePackedReconstruct n _ (dense w).1 (packed w) (dense w).2.1 (dense w).2.2
  have inj : Function.Injective contract := by
    intro w u same
    have eq : short w = short u := congrArg Subtype.val same
    have big : pos w = pos u := (back w).symm.trans ((congrArg expandPair eq).trans (back u))
    let forget : ↥W → ↥(exts P.rel univ) :=
      fun x => ⟨x.val,(mem_minJumpExts.mp x.property).1⟩
    have lists : forget w = forget u := by
      apply (extPosEquiv P.rel).symm.injective
      apply Subtype.ext
      funext i
      obtain ⟨v,rfl⟩ := e.surjective i
      exact congrFun big v
    have sameList := congrArg Subtype.val lists
    exact Subtype.ext sameList
  have bound := Fintype.card_le_of_injective contract inj
  rw [Fintype.card_coe,card_extPos] at bound
  have small := extCount_le_factorial (lt := R) (univ : Finset (Fin n))
  rw [Finset.card_univ,Fintype.card_fin] at small
  exact bound.trans small

theorem count_bound (y : Four) : countFour y ≤ (fours.size y / 2).factorial := by
  have h := y.val.property.2.2.2.2.2
  exact packed_bound _ y.val.val.1.isPoset h (even_size _ y.val.val.1.isPoset h)

end HasseJump.CountingPosition.Paired
