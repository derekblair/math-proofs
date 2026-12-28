import MathProofs.HasseJump.CountingEncodeEnds

/-! # One digit of an exact count, at a binary-sized position

The index is a natural leaf. Its bit length contributes to the size, with
no restriction on the value of an out-of-range index. Cap it before the
list access, since the machine charges that instruction by index value.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param CountingEncode WeightedCNF

def problem (B : Parameterized) (f : B.I → ℕ) : ParamProblem where
  I := B.I × ℕ
  size q := B.size q.1 + q.2.size
  param q := B.param q.1
  Yes q := digit 2 (f q.1) q.2 = 1

def lookupSize (z : List ℕ × ℕ) := z.1.length + z.2.size

variable {M : CostModel} {B : Parameterized} {f : B.I → ℕ}

theorem lookup_time :
    ∃ t, M.Runs (fun z : List ℕ × ℕ => z.1.getD z.2 0) t ∧ PolyIn t lookupSize := by
  obtain ⟨a,first⟩ := M.fst (α := List ℕ) (β := ℕ)
  obtain ⟨b,index⟩ := M.snd (α := List ℕ) (β := ℕ)
  obtain ⟨c,e,len⟩ := M.length (α := ℕ)
  obtain ⟨d,j,read⟩ := M.getD (0 : ℕ)
  let cap := fun z : List ℕ × ℕ => min z.2 z.1.length
  have length := M.comp first len
  have test := M.comp (M.pair index length) M.le
  have clip := M.of_eq (g := cap) (M.branch test index length) fun z => by
    change min z.2 z.1.length =
      (bif decide (z.2 ≤ z.1.length) then z.2 else z.1.length)
    by_cases h : z.2 ≤ z.1.length
    · simp [h,min_eq_left h]
    · simp [h,min_eq_right (le_of_not_ge h)]
  have short (z : List ℕ × ℕ) : z.1.length ≤ lookupSize z := Nat.le_add_right _ _
  have time : PolyIn (fun z : List ℕ × ℕ => a + c * (z.1.length+1)^e) lookupSize :=
    (PolyIn.const a).add ⟨c,e,fun z =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (short z)) _)⟩
  have cmp : PolyIn (fun z : List ℕ × ℕ => Op.cost z.2 z.1.length) lookupSize := by
    refine ⟨1,2,fun z => ?_⟩
    rw [Op.cost,one_mul]
    have le : z.1.length.size ≤ z.1.length := Nat.size_le.mpr Nat.lt_two_pow_self
    apply Nat.pow_le_pow_left
    unfold lookupSize
    omega
  have tc := ((((PolyIn.const b).add time).add cmp).add (PolyIn.const b)).add time
  have access : PolyIn (fun z => d * (cap z + 1)^j) lookupSize :=
    ⟨d,j,fun z => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ ((min_le_right z.2 z.1.length).trans (short z))) _)⟩
  refine ⟨_,M.of_eq (M.comp (M.pair first clip) read) ?_,((PolyIn.const a).add tc).add access⟩
  intro z
  change z.1.getD z.2 0 = z.1.getD (min z.2 z.1.length) 0
  by_cases h : z.2 ≤ z.1.length
  · rw [min_eq_left h]
  · have le := le_of_not_ge h
    rw [min_eq_right le, HasseTreedepth.Param.List.getD_eq_default 0 le,
      HasseTreedepth.Param.List.getD_eq_default 0 (l := z.1) le_rfl]

theorem digit_code (a i : ℕ) :
    enc (decide (digit 2 a i = 1)) = enc (digit 2 a i) := by
  have small : digit 2 a i < 2 := Nat.mod_lt _ (by decide)
  rcases (show digit 2 a i = 0 ∨ digit 2 a i = 1 by omega) with h | h <;> rw [h] <;> rfl

theorem charge {A : Type} (z : B.I → A) {t s : A → ℕ}
    (p : PolyIn t s) (h : FPTBound B fun x => s (z x)) :
    FPTBound B fun x => t (z x) := by
  obtain ⟨g,d,hg⟩ := h
  obtain ⟨c,e,hc⟩ := p
  exact ⟨fun k => Param.sup (fun _ => c) 0 * (g k+1)^e,d*e,fun x =>
    (hc _).trans (query_bound (fun _ => c) e (le_refl 0) (hg x))⟩

private theorem lift {t : B.I → ℕ} (h : FPTBound B t) :
    FPTBound (problem B f).toParameterized fun z => t z.1 := by
  obtain ⟨g,e,hg⟩ := h
  exact ⟨g,e,fun z => (hg z.1).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ z.2.size)) _))⟩

theorem of_counter (h : HasWidth M B f) (run : FPTComputable M B f) :
    FPT M (problem B f) := by
  obtain ⟨_,make,hm⟩ := (word_iff h).mpr run
  obtain ⟨w,_,hw,le⟩ := h
  obtain ⟨a,first⟩ := M.fst (α := B.I) (β := ℕ)
  obtain ⟨b,last⟩ := M.snd (α := B.I) (β := ℕ)
  obtain ⟨_,read,p⟩ := lookup_time (M := M)
  let D := (problem B f).toParameterized
  have pos : FPTBound D (fun z => z.2.size) := by
    refine ⟨fun _ => 1,1,fun z => ?_⟩
    rw [one_mul,pow_one]
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  have sz : FPTBound D (fun z => lookupSize (word (f z.1),z.2)) := by
    obtain ⟨g,e,t⟩ := sum_time (lift (f := f) hw) pos
    refine ⟨g,e,fun z => le_trans ?_ (t z)⟩
    change (digits (f z.1).size 2 (f z.1)).length + z.2.size ≤ w z.1 + z.2.size
    rw [digits_length]
    exact Nat.add_le_add_right (le z.1) _
  have cost := charge (B := D) (fun z => (word (f z.1),z.2)) p sz
  have copy (c : ℕ) : FPTBound D (fun _ => c) := ⟨fun _ => c,0,fun _ => by simp⟩
  have time := sum_time (sum_time (sum_time (copy a) (lift (f := f) hm)) (copy b)) cost
  refine ⟨fun z => decide (digit 2 (f z.1) z.2 = 1),fun _ => decide_eq_true_iff,
    _,M.recode (M.comp (M.pair (M.comp first make) last) read) ?_,time⟩
  intro z
  change enc (decide (digit 2 (f z.1) z.2 = 1)) = enc ((word (f z.1)).getD z.2 0)
  have short : f z.1 < 2^(f z.1).size := Nat.size_le.mp le_rfl
  rw [digit_code,word,digits_getD_eq_digit short]

end HasseJump.CountingPosition
