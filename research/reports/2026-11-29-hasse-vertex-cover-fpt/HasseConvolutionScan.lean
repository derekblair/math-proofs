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

theorem tryShift_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) (old : ℤ) :
    let value := FrameSolve.entry d m (k,y) (.inl (k,x))
    RunsLE tryShift (s[total ↦ enc (w+1) old])
      (s[total ↦ enc (w+1) (if shiftedMatch x y j then value else old)]) (tryCost w h M r) := by
  intro value
  let v := s[total ↦ enc (w+1) old]
  have m0 := p.digits
  have ports : MatchPorts v x y :=
    ⟨m0.row,m0.col,m0.t,m0.u,m0.v,m0.index,m0.first,m0.second⟩
  unfold tryShift tryCost Odometer.guard
  refine (shiftMatch_runs ports j tag).seq (selectFlag ?_)
  by_cases hit : shiftedMatch x y j = true
  · rw [if_pos hit,if_pos hit]
    have match' := of_decide_eq_true (show decide
      (digitsOf y.val = bump (digitsOf x.val) (Exec.number r j).val) = true from hit)
    have hv : value = -sampleEntry h t k.val (Exec.number r j).val :=
      (ce_shift d m x y k j match').trans (congrArg Neg.neg (hd k j))
    rw [hv]
    have erase := erase_runs p.dest (enc (w+1) old)
    rw [enc_length] at erase
    exact erase.seq (writeNeg_runs p hm j tag)
  · rw [if_neg hit,if_neg hit]
    exact Runs.nop.le (Nat.zero_le _)

def scanShifts : Flow Reg := .seq writeZero (times (work 11) (work 63) tryShift)

def scanCost (w h M r : ℕ) := 3*w+7 + (r*(tryCost w h M r+1)+r+2)

theorem scanShifts_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = [])
    (diff : digitsOf y.val ≠ digitsOf x.val) :
    RunsLE scanShifts s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (scanCost w h M r) := by
  classical
  let value := FrameSolve.entry d m (k,y) (.inl (k,x))
  let seen := fun i : ℕ => ∃ j : Alphabet r, r-i ≤ (Exec.number r j).val ∧ shiftedMatch x y j = true
  let acc := fun i => if seen i then value else 0
  have start : acc 0 = 0 := by
    unfold acc
    apply if_neg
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
      RunsLE tryShift ((S i)[work 11 ↦ unary (r-i-1)][work 63 ↦ unary (i+1)])
        (S (i+1)) (tryCost w h M r) := by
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
      · rw [if_pos hit]
        unfold acc
        rw [if_pos (next.mpr (.inl hit))]
      · have same : seen (i+1) ↔ seen i := next.trans (or_iff_right hit)
        rw [if_neg hit]
        simp only [acc,same]
    have tag : borrowed s (work 11) (work 63) (i+1) n (work 11) =
        unary (Exec.number r j).val := by rw [num] <;> rfl
    have run := tryShift_runs (p.indexed (i+1) n) hm hd j tag (acc i)
    change RunsLE tryShift _
      ((borrowed s (work 11) (work 63) (i+1) n)[total ↦ enc (w+1)
        (if shiftedMatch x y j then value else acc i)]) _ at run
    rw [update] at run
    refine run.congr ?_ rfl le_rfl
    funext b
    by_cases c : b = work 11
    · subst b
      change unary n = unary (r-i-1)
      rw [Nat.sub_sub]
    by_cases a0 : b = work 63
    · subst b; rfl
    simp [S,borrowed,Function.update_apply,c,a0]
  have loop := Grid.times_loop (I := work 11) (I' := work 63) (p := tryShift)
    (by decide) r S _ (fun _ _ => rfl) (fun _ _ => rfl) body
  refine (writeZero_runs p).seq (loop.congr ?_ ?_ le_rfl)
  · funext b
    by_cases a0 : b = work 11
    · subst b; exact count.symm
    by_cases c : b = work 63
    · subst b; exact spare.symm
    simp [S,borrowed,Function.update_apply,a0,c,start]
  · funext b
    by_cases a0 : b = work 11
    · subst b; exact count.symm
    by_cases c : b = work 63
    · subst b; exact spare.symm
    simp [S,borrowed,Function.update_apply,a0,c,finish] <;> rfl

def sameSlot : Flow Reg := .seq directMatch (.test (popCode (work 52)) writeOne scanShifts)

def sameCost (w h M r : ℕ) := copyDigitsCost M r + matchCost M r + (scanCost w h M r + 1)

theorem sameSlot_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (spare : s (work 63) = []) :
    RunsLE sameSlot s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (k,x)))])
      (sameCost w h M r) := by
  unfold sameSlot sameCost
  refine (directMatch_runs p.digits).seq (selectFlag ?_)
  simp only [decide_eq_true_eq]
  by_cases eq : digitsOf y.val = digitsOf x.val
  · rw [if_pos eq,ce_same d m x y k eq]
    exact (writeOne_runs p).mono (Nat.le_add_right _ _)
  · rw [if_neg eq]
    exact scanShifts_runs p hm hd count spare eq

def ordinaryCE : Flow Reg :=
  .seq (cmpFlow (work 10) (work 55) (work 50) (work 51) (work 52) (· == .eq))
    (.test (popCode (work 52)) (.seq (dropAll (work 55)) sameSlot)
      (.seq (dropAll (work 55)) writeZero))

def ceCost (w h M r : ℕ) := 3*M+3 + (M+1 + sameCost w h M r + 1)

theorem ordinaryCE_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (l : Fin M) :
    RunsLE ordinaryCE (s[work 55 ↦ unary l.val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inl (l,x)))])
      (ceCost w h M r) := by
  let v := s[work 55 ↦ unary l.val]
  have cmp := cmpFlow_runs (X := work 10) (Y := work 55) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (s := v) (x := k.val) (y := l.val) p.slot rfl p.digits.t p.digits.u
  rw [compare_eq_eq] at cmp
  have clear := erase_runs tag (unary l.val)
  rw [length_unary] at clear
  unfold ordinaryCE ceCost
  refine (cmp.le (b := 3*M+3) (by omega)).seq (selectFlag ?_)
  simp only [decide_eq_true_eq]
  by_cases eq : k = l
  · subst l
    rw [if_pos (rfl : k.val = k.val)]
    exact (clear.seq (sameSlot_runs p hm hd count spare)).mono (by omega)
  · have ne : k.val ≠ l.val := fun e => eq (Fin.ext e)
    rw [if_neg ne,ce_other d m x y k l eq]
    exact (clear.seq (writeZero_runs p)).mono (by unfold sameCost scanCost; omega)

end HasseCounting.Stack.SampleSweep.SystemTables
