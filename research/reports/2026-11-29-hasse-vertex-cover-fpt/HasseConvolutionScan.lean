import HasseCoefficientWord

/-! For a nondiagonal column of the correct slot, try all inactive
coordinates. After i iterations, total holds the entry if one of the
last i coordinates hit, and zero otherwise. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {M r w h t : ℕ} {k : Fin M} {m : Fin M → ℕ}
  {x : OffsetBelow (Alphabet r) (Fintype.card (Fin M))}
  {y : OffsetLE (Alphabet r) (Fintype.card (Fin M))}
  {d : Fin M → Alphabet r → ℤ}

def tryShift : Flow Reg :=
  .seq shiftMatch (Odometer.guard (work 52) (.seq (dropAll total) writeNeg))

def tryCost (w h M r : ℕ) := shiftMatchCost M r + ((w+1+1 + negCost w h M r)+1)

def tryTicks (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :=
  shiftMatchTicks x y j + ((if shiftedMatch x y j then w+1+1 + negTicks w h k j else 0) + 1)

theorem tryTicks_le (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :
    tryTicks w h k x y j ≤ tryCost w h M r := by
  unfold tryTicks tryCost
  refine Nat.add_le_add (shiftMatchTicks_le x y j) ?_
  have := negTicks_le w h k j
  split <;> omega

theorem tryShift_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) (old : ℤ) :
    let value := FrameSolve.entry d m (k,y) (.inl (k,x))
    Runs tryShift (s[total ↦ enc (w+1) old])
      (s[total ↦ enc (w+1) (if shiftedMatch x y j then value else old)])
      (tryTicks w h k x y j) := by
  intro value
  let v := s[total ↦ enc (w+1) old]
  have m0 := p.digits
  have ports : MatchPorts v x y :=
    ⟨m0.row,m0.col,m0.t,m0.u,m0.v,m0.index,m0.first,m0.second⟩
  unfold tryShift tryTicks Odometer.guard
  refine (shiftMatch_exact ports j tag).seq (selectFlag_exact ?_)
  by_cases hit : shiftedMatch x y j = true
  · simp only [ite_eq_left hit]
    have match' := of_decide_eq_true (show decide
      (digitsOf y.val = bump (digitsOf x.val) (Exec.number r j).val) = true from hit)
    have hv : value = -sampleEntry h t k.val (Exec.number r j).val :=
      (ce_shift d m x y k j match').trans (congrArg Neg.neg (hd k j))
    rw [hv]
    have erase := erase_exact p.dest (enc (w+1) old)
    rw [enc_length] at erase
    exact erase.seq (writeNeg_exact p hm j tag)
  · simp only [ite_eq_right hit]
    exact Runs.nop

theorem tryShift_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) (old : ℤ) :
    let value := FrameSolve.entry d m (k,y) (.inl (k,x))
    RunsLE tryShift (s[total ↦ enc (w+1) old])
      (s[total ↦ enc (w+1) (if shiftedMatch x y j then value else old)]) (tryCost w h M r) :=
  (tryShift_exact p hm hd j tag old).le (tryTicks_le w h k x y j)

def scanShifts : Flow Reg := .seq writeZero (times (work 11) (work 63) tryShift)

def scanCost (w h M r : ℕ) := 3*w+7 + (r*(tryCost w h M r+1)+r+2)

/-- After the two counters move, the coordinate on the index stack is
r-(i+1). No iteration is skipped after a successful comparison. -/
def shiftStepTicks (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (i : ℕ) :=
  if hi : i < r then tryTicks w h k x y ((Exec.number r).symm ⟨r-(i+1),Nat.sub_lt (Nat.zero_lt_of_lt hi) (Nat.succ_pos i)⟩) else 0

def scanShiftTicks (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :=
  3*(w+1)+2 + ((∑ i ∈ Finset.range r, (shiftStepTicks w h k x y i + 1)) + r + 2)

theorem scanShiftTicks_le (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    scanShiftTicks w h k x y ≤ scanCost w h M r := by
  have bound : (∑ i ∈ Finset.range r, (shiftStepTicks w h k x y i + 1)) ≤
      ∑ _i ∈ Finset.range r, (tryCost w h M r + 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [shiftStepTicks,dite_eq_left (Finset.mem_range.mp hi)]
    exact Nat.add_le_add_right (tryTicks_le w h k x y _) 1
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  unfold scanShiftTicks scanCost
  omega

theorem scanShifts_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = [])
    (diff : digitsOf y.val ≠ digitsOf x.val) :
    Runs scanShifts s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (scanShiftTicks w h k x y) := by
  classical
  let value := FrameSolve.entry d m (k,y) (.inl (k,x))
  let seen := fun i : ℕ => ∃ j : Alphabet r, r-i ≤ (Exec.number r j).val ∧ shiftedMatch x y j = true
  let acc := fun i => if seen i then value else 0
  have start : acc 0 = 0 := by
    unfold acc
    apply ite_eq_right
    rintro ⟨j,le,_⟩
    exact (Nat.not_le.mpr (Exec.number r j).isLt) le
  have finish : acc r = value := by
    unfold acc
    split
    · rfl
    · rename_i miss
      symm
      apply ce_miss d m x y k diff
      intro j eq
      exact miss ⟨j,by omega,decide_eq_true eq⟩
  let S := fun i => (borrowed s (work 11) (work 63) i (r-i))[total ↦ enc (w+1) (acc i)]
  have body (i : ℕ) (hi : i < r) :
      Runs tryShift ((S i)[work 11 ↦ unary (r-i-1)][work 63 ↦ unary (i+1)])
        (S (i+1)) (shiftStepTicks w h k x y i) := by
    let n := r-(i+1)
    let j := (Exec.number r).symm ⟨n,by unfold n; omega⟩
    have num : (Exec.number r j).val = n := by simp [j]
    have next : seen (i+1) ↔ shiftedMatch x y j = true ∨ seen i := by
      constructor
      · rintro ⟨l,le,hit⟩
        by_cases eq : (Exec.number r l).val = n
        · have same : l = j := (Exec.number r).injective (Fin.ext (eq.trans num.symm))
          exact .inl (same ▸ hit)
        · exact .inr ⟨l,by unfold n at eq; omega,hit⟩
      · rintro (hit|⟨l,le,hit⟩)
        · exact ⟨j,num.ge,hit⟩
        · exact ⟨l,by omega,hit⟩
    have update : (if shiftedMatch x y j then value else acc i) = acc (i+1) := by
      by_cases hit : shiftedMatch x y j = true
      · rw [ite_eq_left hit]
        unfold acc
        rw [ite_eq_left (next.mpr (.inl hit))]
      · have same : seen (i+1) ↔ seen i := next.trans (or_iff_right hit)
        rw [ite_eq_right hit]
        simp only [acc,same]
    have tag : borrowed s (work 11) (work 63) (i+1) n (work 11) =
        unary (Exec.number r j).val := by rw [num]; rfl
    have run := tryShift_exact (p.indexed (i+1) n) hm hd j tag (acc i)
    change Runs tryShift _
      ((borrowed s (work 11) (work 63) (i+1) n)[total ↦ enc (w+1)
        (if shiftedMatch x y j then value else acc i)]) _ at run
    rw [update] at run
    have input :
        (borrowed s (work 11) (work 63) (i+1) n)[total ↦ enc (w+1) (acc i)] =
          (S i)[work 11 ↦ unary (r-i-1)][work 63 ↦ unary (i+1)] := by
      funext reg
      by_cases c : reg = work 11
      · subst reg
        change unary n = unary (r-i-1)
        rw [Nat.sub_sub]
      by_cases a0 : reg = work 63
      · subst reg; rfl
      simp [S,borrowed,Function.update_apply,c,a0]
    rw [input] at run
    rw [shiftStepTicks,dite_eq_left hi]
    exact run
  have loop := Grid.times_loop_exact (I := work 11) (I' := work 63) (p := tryShift)
    (by decide) r S (shiftStepTicks w h k x y) (fun _ _ => rfl) (fun _ _ => rfl) body
  have init : S 0 = s[total ↦ enc (w+1) 0] := by
    funext reg
    by_cases a0 : reg = work 11
    · subst reg; exact count.symm
    by_cases c : reg = work 63
    · subst reg; exact spare.symm
    simp [S,borrowed,Function.update_apply,a0,c,start]
  rw [init] at loop
  refine (writeZero_exact p).seq (loop.congr ?_ rfl)
  funext reg
  by_cases a0 : reg = work 11
  · subst reg; exact count.symm
  by_cases c : reg = work 63
  · subst reg; exact spare.symm
  simp [S,borrowed,Function.update_apply,a0,c,finish]
  rfl

theorem scanShifts_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = [])
    (diff : digitsOf y.val ≠ digitsOf x.val) :
    RunsLE scanShifts s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (scanCost w h M r) :=
  (scanShifts_exact p hm hd count spare diff).le (scanShiftTicks_le w h k x y)

def sameSlot : Flow Reg := .seq directMatch (.test (popCode (work 52)) writeOne scanShifts)

def sameCost (w h M r : ℕ) := copyDigitsCost M r + matchCost M r + (scanCost w h M r + 1)

def sameTicks (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :=
  directMatchTicks x y + ((if digitsOf y.val = digitsOf x.val then 3*w+7
    else scanShiftTicks w h k x y) + 1)

theorem sameTicks_le (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    sameTicks w h k x y ≤ sameCost w h M r := by
  unfold sameTicks sameCost
  refine Nat.add_le_add (directMatchTicks_le x y) (Nat.add_le_add_right ?_ 1)
  split
  · unfold scanCost
    omega
  · exact scanShiftTicks_le w h k x y

theorem sameSlot_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = []) :
    Runs sameSlot s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (sameTicks w h k x y) := by
  unfold sameSlot sameTicks
  refine (directMatch_exact p.digits).seq (selectFlag_exact ?_)
  simp only [decide_eq_true_eq]
  by_cases eq : digitsOf y.val = digitsOf x.val
  · simp only [ite_eq_left eq,ce_same d m x y k eq]
    exact writeOne_exact p
  · simp only [ite_eq_right eq]
    exact scanShifts_exact p hm hd count spare eq

theorem sameSlot_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = []) :
    RunsLE sameSlot s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (sameCost w h M r) :=
  (sameSlot_exact p hm hd count spare).le (sameTicks_le w h k x y)

def ordinaryCE : Flow Reg :=
  .seq (cmpFlow (work 10) (work 55) (work 50) (work 51) (work 52) (· == .eq))
    (.test (popCode (work 52)) (.seq (dropAll (work 55)) sameSlot)
      (.seq (dropAll (work 55)) writeZero))

def ceCost (w h M r : ℕ) := 3*M+3 + (M+1 + sameCost w h M r + 1)

def ceTicks (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (l : Fin M) :=
  3*min k.val l.val+3 + (l.val+1 +
    (if k.val = l.val then sameTicks w h k x y else 3*(w+1)+2) + 1)

theorem ceTicks_le (w h : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (l : Fin M) :
    ceTicks w h k x y l ≤ ceCost w h M r := by
  have le := sameTicks_le w h k x y
  unfold ceTicks ceCost
  split
  · omega
  · unfold sameCost scanCost
    omega

theorem ordinaryCE_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (l : Fin M) :
    Runs ordinaryCE (s[work 55 ↦ unary l.val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (l,x)))])
      (ceTicks w h k x y l) := by
  let v := s[work 55 ↦ unary l.val]
  have cmp := cmpFlow_runs (X := work 10) (Y := work 55) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (s := v) (x := k.val) (y := l.val) p.slot rfl p.digits.t p.digits.u
  rw [compare_eq_eq] at cmp
  have clear := erase_exact tag (unary l.val)
  rw [length_unary] at clear
  unfold ordinaryCE ceTicks
  refine cmp.seq (selectFlag_exact ?_)
  simp only [decide_eq_true_eq]
  by_cases eq : k = l
  · subst l
    simp only
    exact clear.seq (sameSlot_exact p hm hd count spare)
  · have ne : k.val ≠ l.val := fun e => eq (Fin.ext e)
    simp only [ite_eq_right ne,ce_other d m x y k l eq]
    exact clear.seq (writeZero_exact p)

theorem ordinaryCE_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (l : Fin M) :
    RunsLE ordinaryCE (s[work 55 ↦ unary l.val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (l,x)))])
      (ceCost w h M r) :=
  (ordinaryCE_exact p hm hd count tag spare l).le (ceTicks_le w h k x y l)

end HasseCounting.Stack.SampleSweep.SystemTables
