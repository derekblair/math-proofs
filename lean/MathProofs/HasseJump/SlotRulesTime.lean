import MathProofs.HasseJump.SlotDispatch
import MathProofs.HasseJump.SlotCompilerTime

/-! # Generating the local rules in the cost model

The caller provides only the request. The machine constructs its own
padding, and the time and output size bounds charge that computation.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param Finset
noncomputable section

def generate (k n m : ℕ) (a : Node) (l r : Frame) : Piece :=
  let Z := targetPins a l r
  if support a l r ⊆ range k then
    (listing (support a l r),assemble m (rows n (capped k Z.card)) (dispatch k n a l r))
  else ([],[],[])

theorem generate_eq (k n m : ℕ) (a : Node) (l r : Frame) :
    generate k n m a l r = rules (k,n,m,a,l,r) := by
  let Z := targetPins a l r
  change _ = if support a l r ⊆ range k then make n m a l r else ([],[],[])
  by_cases h : support a l r ⊆ range k
  · have bound : Z.card ≤ 4*k := (supports_small h).1
    have eq : assemble m (rows n (capped k Z.card)) (dispatch k n a l r) =
        block m (order Z n) (instructions n a l r Z) := by
      rw [capped,min_eq_left bound,← order_codes]
      apply assemble_eq
      intro u hu
      rw [dispatch_eq h,decode_code hu]
    simp only [generate,ite_eq_left h]
    exact congrArg (Prod.mk (listing (support a l r))) eq
  · simp only [generate,ite_eq_right h]

variable {M : CostModel}

theorem pts_padded : PTS M fun q : Padded => rules q.val.1 := by
  have raw : PTS M fun q : Padded => q.val := PTS.ident.recode fun _ => rfl
  have k := raw.fst'.fst'
  have n := raw.fst'.snd'.fst'
  have m := raw.fst'.snd'.snd'.fst'
  have a := raw.fst'.snd'.snd'.snd'.fst'
  have l := raw.fst'.snd'.snd'.snd'.snd'.fst'
  have r := raw.fst'.snd'.snd'.snd'.snd'.snd'
  have cols := pts_support a l r
  have table := pts_rows (PTS.ident (α := Padded)) n (pts_card (pts_targetPins a l r))
  have out := pts_assemble (fun q : Padded =>
      let t := q.val.1.2.2.2
      dispatch q.val.1.1 q.val.1.2.1 t.1 t.2.1 t.2.2) m table
    (pts_dispatch PTS.fst (pts_up n) (pts_up a) (pts_up l) (pts_up r) PTS.snd)
  have code : PTS M fun q : Padded =>
      let t := q.val.1.2.2.2
      generate q.val.1.1 q.val.1.2.1 q.val.1.2.2.1 t.1 t.2.1 t.2.2 :=
    PTS.ite (c := fun q : Padded =>
      let t := q.val.1.2.2.2
      support t.1 t.2.1 t.2.2 ⊆ range q.val.1.1)
      (pts_palette k a l r).1 (cols.pair out) (PTS.const ([],[],[]))
  refine code.of_eq ?_
  rintro ⟨⟨⟨k',n',m',a',l',r'⟩,_⟩,_⟩
  exact (generate_eq k' n' m' a' l' r').symm

private def padding (q : ℕ × Job) := (8*q.1+1)^(4*q.1)

private def pad (q : ℕ × Job) : Padded := ⟨(q,padding q),le_rfl⟩

private theorem poly_pad : PolyIn (fun q => padding q + csize q) (charge allowance) := by
  have self : PolyIn (charge allowance) (charge allowance (A := Job)) := PolyIn.self
  refine ((self.mul self).add self).mono fun q => ?_
  refine Nat.add_le_add ?_ (Nat.le_add_right _ _)
  have h := power_allowance q.1
  rw [pow_two] at h
  exact h.trans (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _))

/-- All requests, without a tape or a validity hypothesis. -/
theorem rules_time : Within M (charge allowance) rules := by
  have k : PTS M fun q : ℕ × Job => q.1 := PTS.fst
  obtain ⟨t,run,lim⟩ := Frontier.unpadPower (f := rules)
    (((PTS.const 8).mul k).add (PTS.const 1)) ((PTS.const 4).mul k) pts_padded
  have space : PolyIn (fun q => csize (pad q)) (charge allowance) := by
    refine (poly_pad.add (PolyIn.const 2)).mono fun q => ?_
    change csize (q,padding q) ≤ padding q + csize q + 2
    rw [csize_prod,csize_nat]
    omega
  exact ⟨⟨t,run,PolyIn.comp (f := id) lim poly_pad⟩,
    PolyIn.comp (f := pad) (pts_padded (M := M)).2 space⟩

theorem emission_time : Within M (charge allowance) emitter := compiler_time rules_time

theorem indexing_time :
    Within M (fun q : Input => csize q + allowance (q.1.1+2)) (counts (reduced emitter)) ∧
    Within M (querySize allowance) (walk (reduced emitter)) ∧
    Within M (fun q : PosetCode × Source × Binary.Word => csize q + allowance (q.2.1.1+2))
      (optimal (reduced emitter)) :=
  index_time rules_time

end
end HasseJump.Clique.Slots.Syntax.Compiler
