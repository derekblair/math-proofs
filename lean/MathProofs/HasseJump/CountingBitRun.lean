import MathProofs.HasseJump.CountingBitCost

/-! # Running the position queries on the prepared rows

Use one map for the positions in a row and a second map for all rows.
All time estimates count occurrences, including duplicated questions.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingEncode CountingPosition
open HasseJump.AnchorOrder (Batch Four fours countFour)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

private theorem product {B : Parameterized} {s t : B.I → ℕ}
    (hs : FPTBound B s) (ht : FPTBound B t) : FPTBound B (fun x => s x * t x) := by
  obtain ⟨f,d,h⟩ := hs
  obtain ⟨g,e,k⟩ := ht
  refine ⟨fun i => f i * g i,d+e,fun x => (Nat.mul_le_mul (h x) (k x)).trans_eq ?_⟩
  dsimp only
  rw [pow_add]
  ac_rfl

private theorem query_size (p : Four × ℕ) :
    (problem fours countFour).size p ≤ csize p := by
  have n : fours.size p.1 ≤ csize p.1 :=
    p.1.val.val.1.code.N_le_csize.trans (csize_fst_le p.1.val.val)
  have i : p.2.size ≤ p.2 := Nat.size_le.mpr Nat.lt_two_pow_self
  change fours.size p.1 + p.2.size ≤ csize p.1 + (p.2+1) + 1
  omega

theorem position_replies (h : FPT M (problem fours countFour)) :
    ∃ v, M.Runs (List.map reply) v ∧ FPTBound P.base (fun x => v (r.bitRows x)) := by
  obtain ⟨t,run,g,e,cost⟩ := digit_time h
  obtain ⟨c,inside⟩ := M.mapList run
  obtain ⟨a,keep⟩ := M.fst (α := Batch.Tagged) (β := List (Four × ℕ))
  obtain ⟨b,take⟩ := M.snd (α := Batch.Tagged) (β := List (Four × ℕ))
  let time := fun z : Row => a + (b + c * ((z.2.map t).sum + z.2.length + 1))
  have step : M.Runs reply time := M.pair keep (M.comp take inside)
  obtain ⟨d,outside⟩ := M.mapList step
  let s := fun x => csize (r.bitRows x)
  have size : FPTBound P.base s := r.bit_size
  obtain ⟨l,j,cap⟩ := r.bit_size
  let factor := fun k => Param.sup g (2*((r.bound k)^2+1)) * (l k+1)^e
  let each := fun x => factor (P.base.param x) * (P.base.size x+1)^(j*e)
  have one : FPTBound P.base each := ⟨factor,j*e,fun _ => le_rfl⟩
  have fixed (m : ℕ) : FPTBound P.base (fun _ => m) := ⟨fun _ => m,0,fun _ => by simp⟩
  let per := fun x => a + (b + c * (s x * each x + s x + 1))
  have row : FPTBound P.base per :=
    sum_time (fixed a) (sum_time (fixed b) (product (fixed c)
      (sum_time (sum_time (product size one) size) (fixed 1))))
  have lim := product (fixed d) (sum_time (sum_time (product size row) size) (fixed 1))
  obtain ⟨k,m,upper⟩ := lim
  refine ⟨_,outside,k,m,fun x => le_trans ?_ (upper x)⟩
  have bound (z : Row) (hz : z ∈ r.bitRows x) : time z ≤ per x := by
    have sub : csize z.2 ≤ s x := (csize_snd_le z).trans (csize_le_of_mem hz)
    have len := (length_le_csize z.2).trans sub
    have atom (p : Four × ℕ) (hp : p ∈ z.2) : t p ≤ each x := by
      have small := (query_size p).trans ((csize_le_of_mem hp).trans (sub.trans (cap x)))
      exact (cost p).trans (query_bound g e (r.bit_deletions x z hz p hp) small)
    have sum := (sum_map_le_of_mem (v := t) atom).trans (Nat.mul_le_mul_right _ len)
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add sum len) 1)) b) a
  have len : (r.bitRows x).length ≤ s x := length_le_csize _
  have sum := (sum_map_le_of_mem (v := time) bound).trans (Nat.mul_le_mul_right _ len)
  exact Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.add_le_add sum len) 1)

def PositionRun : Prop :=
  ∃ t, M.Runs (fun x => ((r.bitRows x).map reply,word (P.value x))) t ∧
    FPTBound P.base fun x => t x + csize (r.ask x) + csize (r.bitRows x) +
      csize ((r.bitRows x).map reply) + csize (word (P.value x))

theorem position_run (cost : r.PositionCost) (h : FPT M (problem fours countFour)) :
    r.PositionRun := by
  obtain ⟨finish,t,u,correct,ask,read,lim⟩ := cost
  obtain ⟨v,fill,hv⟩ := r.position_replies h
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  obtain ⟨b,keep⟩ := M.snd (α := P.base.I) (β := Batch.Mail)
  have copy : FPTBound P.base (fun _ => a+b) := ⟨fun _ => a+b,0,fun _ => by simp⟩
  obtain ⟨g,e,bound⟩ := sum_time (sum_time lim hv) copy
  have run := M.comp (M.pair save (M.comp ask fill)) (M.pair keep read)
  refine ⟨_,M.of_eq run ?_,g,e,fun x => ?_⟩
  · intro x
    exact congrArg (fun y => ((r.bitRows x).map reply,y)) (correct x).symm
  · apply le_trans _ (bound x)
    apply le_of_eq
    change a + (t x + v (r.bitRows x)) + (b + u (x,(r.bitRows x).map reply)) +
      csize (r.ask x) + csize (r.bitRows x) + csize ((r.bitRows x).map reply) +
      csize (word (P.value x)) = _
    ac_rfl

end HasseJump.WeightedCNF.JumpReduction
