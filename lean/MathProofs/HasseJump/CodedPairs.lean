import MathProofs.HasseJump.Relabel

/-! # The optimum and the private pairs on the numerical order matrix -/
namespace HasseJump
open HasseTreedepth Param Finset

/-- The entry after each even index is its odd partner, and this step is a bump. -/
def KnownPairs (P : PosetCode) : Prop :=
  ∀ w ∈ minJumpExts (R := P.rel) univ, ∀ i : Fin P.N, i.val % 2 = 0 →
    ∃ j : Fin P.N, j.val = i.val + 1 ∧ P.rel i j ∧ nextOf w i = some j

private theorem next_map {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (l : List X) (x : X) :
    nextOf (l.map e) (e x) = (nextOf l x).map e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,nextOf_cons,nextOf_cons]
    by_cases h : a = x
    · rw [ite_eq_left (congrArg e h),ite_eq_left h]
      cases l <;> rfl
    · have ne : e a ≠ e x := fun eq => h (e.injective eq)
      rw [ite_eq_right ne,ite_eq_right h,ih]

/-- An optimal list after renaming is the renaming of an optimal list. -/
theorem minJumpExts_equiv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {R : X → X → Prop} {S : Y → Y → Prop} [DecidableRel R] [DecidableRel S]
    (e : X ≃ Y) (h : ∀ u v, R u v ↔ S (e u) (e v)) {l : List Y}
    (hl : l ∈ minJumpExts (R := S) univ) :
    ∃ w ∈ minJumpExts (R := R) univ, w.map e = l := by
  have hu : (univ : Finset X).map e.toEmbedding = univ :=
    eq_univ_of_forall fun y => mem_map.mpr ⟨e.symm y,mem_univ _,e.apply_symm_apply y⟩
  obtain ⟨ext,best⟩ := mem_minJumpExts.mp hl
  rw [← hu,exts_map (ltX := R) (ltY := S) e.toEmbedding univ (fun u _ v _ => h u v)] at ext
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ext
  refine ⟨w,mem_minJumpExts.mpr ⟨hw,?_⟩,rfl⟩
  have eq : bumps S (w.map e.toEmbedding) = bumps R w :=
    bumps_map e.toEmbedding (fun u _ v _ => h u v)
  rw [eq,maxBumps_equiv e h] at best
  exact best

theorem jumpNumber_lift (P : Poset) : jumpNumber (liftPoset P).val = P.code.N - 1 := by
  have : Std.Irrefl P.code.rel := ⟨P.isPoset.irrefl⟩
  have : IsTrans _ P.code.rel := ⟨P.isPoset.trans⟩
  change 2 * P.code.N - 1 - maxBumps (R := (liftCode P.code).rel) univ = _
  rw [maxBumps_equiv (Y := Fin (liftCode P.code).N)
    (R := LiftRel (Covers P.code.rel)) (S := (liftCode P.code).rel)
    (copyE P.code) (liftCode_relabel P.code),maxBumps_lift,Fintype.card_fin]
  omega

theorem knownPairs_lift (P : PosetCode) (hP : P.IsPoset) : KnownPairs (liftCode P) := by
  have : Std.Irrefl P.rel := ⟨hP.irrefl⟩
  have : IsTrans _ P.rel := ⟨hP.trans⟩
  intro w hw i hi
  obtain ⟨l,hl,rfl⟩ := minJumpExts_equiv (Y := Fin (liftCode P).N)
    (R := LiftRel (Covers P.rel)) (S := (liftCode P).rel)
    (copyE P) (liftCode_relabel P) hw
  obtain ⟨⟨v,b⟩,rfl⟩ := (copyE P).surjective i
  change (2 * v.val + b.toNat) % 2 = 0 at hi
  have low : b = false := by
    cases b with
    | false => rfl
    | true =>
      rw [Bool.toNat_true] at hi
      omega
  subst b
  refine ⟨copyE P (v,true),rfl,(liftCode_relabel P _ _).mp ⟨rfl,rfl,Or.inl rfl⟩,?_⟩
  exact (next_map (copyE P) l (v,false)).trans
    (congrArg (Option.map (copyE P)) (nextOf_minJumpExts_lift (lt := P.rel) hl v))

end HasseJump
