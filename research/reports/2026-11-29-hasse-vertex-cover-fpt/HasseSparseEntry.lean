import HasseReadIndices

/-! Coefficients at decoded indices. The only possible shifted match
increments a single row digit. The same bounded unary increment works
for a convolution candidate and for the given population coordinate. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ}

theorem digits_injective : Function.Injective (digitsOf (r := r)) := by
  intro x y h
  funext j
  have eq := congrArg (fun l => vector r l (Exec.number r j)) h
  simpa [vector,digitsOf] using eq

theorem bump_digits (x : Alphabet r → ℕ) (j : Alphabet r) :
    bump (digitsOf x) (Exec.number r j).val = digitsOf (x + CoMoMContraction.e j) := by
  apply List.ext_getElem
  · simp [length_bump,digitsOf]
  intro i hi hi'
  let k : Fin r := ⟨i,by simpa [digitsOf] using hi'⟩
  have eq : (Exec.number r j).val = k.val ↔ (Exec.number r).symm k = j := by
    constructor
    · intro same
      rw [← show Exec.number r j = k from Fin.ext same,Equiv.symm_apply_apply]
    · intro same
      rw [← same,Equiv.apply_symm_apply]
  rw [getElem_bump]
  simp only [digitsOf,List.getElem_ofFn,Pi.add_apply,CoMoMContraction.e]
  by_cases same : (Exec.number r j).val = k.val
  · rw [ite_eq_left same,ite_eq_left (eq.mp same)]
  · rw [ite_eq_right same,ite_eq_right (mt eq.mpr same)]

variable (d : Fin M → Alphabet r → ℤ) (m : Fin M → ℕ)
  (a : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
  (b : OffsetLE (Alphabet r) (Fintype.card (Fin M)))

theorem step_match (j : Alphabet r) :
    digitsOf b.val = bump (digitsOf a.val) (Exec.number r j).val ↔ b = liftStep a j := by
  rw [bump_digits,digits_injective.eq_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem step_unique : Function.Injective (liftStep a) := by
  intro i j h
  have same := congrArg (fun x : OffsetLE (Alphabet r) (Fintype.card (Fin M)) => x.val i) h
  by_contra ne
  simp [liftStep,CoMoMContraction.e,ne] at same

theorem step_ne (j : Alphabet r) : liftStep a j ≠ liftBelow a := by
  intro h
  have same := congrArg (fun x : OffsetLE (Alphabet r) (Fintype.card (Fin M)) => x.val j) h
  simp [liftStep,liftBelow,CoMoMContraction.e] at same

private theorem indicator (x y : Unknown (Alphabet r) (Fin M)) :
    (Pi.single x 1 : Unknown (Alphabet r) (Fin M) → ℤ) y = if x = y then 1 else 0 := by
  rw [Pi.single_apply]
  split_ifs <;> simp_all

theorem ce_other (k l : Fin M) (ne : k ≠ l) :
    FrameSolve.entry d m (k,b) (.inl (l,a)) = 0 := by
  simp [FrameSolve.entry,indicator,ne]

theorem ce_same (k : Fin M) (same : digitsOf b.val = digitsOf a.val) :
    FrameSolve.entry d m (k,b) (.inl (k,a)) = 1 := by
  have eq : b = liftBelow a := Subtype.ext (digits_injective same)
  have ne (j) := (step_ne a j).symm
  simp [FrameSolve.entry,indicator,eq,ne]

theorem ce_shift (k : Fin M) (j : Alphabet r)
    (same : digitsOf b.val = bump (digitsOf a.val) (Exec.number r j).val) :
    FrameSolve.entry d m (k,b) (.inl (k,a)) = -d k j := by
  rw [(step_match a b j).mp same,FrameSolve.entry,Finset.sum_eq_single j]
  · simp [indicator,step_ne]
  · intro i _ ne
    have diff : liftStep a j ≠ liftStep a i := fun h => ne (step_unique a h.symm)
    simp [indicator,diff]
  · simp

theorem ce_miss (k : Fin M) (diff : digitsOf b.val ≠ digitsOf a.val)
    (miss : ∀ j : Alphabet r, digitsOf b.val ≠ bump (digitsOf a.val) (Exec.number r j).val) :
    FrameSolve.entry d m (k,b) (.inl (k,a)) = 0 := by
  have base : b ≠ liftBelow a := fun h => diff (congrArg digitsOf (congrArg Subtype.val h))
  have next (j) : b ≠ liftStep a j := mt (step_match a b j).mpr (miss j)
  simp [FrameSolve.entry,indicator,base,next]

theorem pc_value (k : Fin M) (j : Alphabet r) :
    FrameSolve.entry d m (k,b) (.inr (j,a)) =
      if digitsOf b.val = bump (digitsOf a.val) (Exec.number r j).val
        then (m k : ℤ) * d k j else 0 := by
  rw [FrameSolve.entry,Finset.sum_eq_single k]
  · simp [indicator,step_match,mul_ite]
  · intro i _ ne
    simp [indicator,ne.symm]
  · simp

def bumpRow : Flow Reg :=
  bumpFlow (work 54) (work 50) (work 59) (work 51) (work 56)

def bumpAtTicks (j : Alphabet r) :=
  let k := (Exec.number r j).val
  2*seekTicks (digitsOf a.val) k + k + 2

theorem bumpAt_exact {s : Store Reg} {X : Reg}
    (regs : [X,work 50,work 59,work 51,work 56].Nodup) (j : Alphabet r)
    (digits : s X = ulist (digitsOf a.val))
    (index : s (work 59) = unary (Exec.number r j).val)
    (t : s (work 50) = []) (u : s (work 51) = []) (v : s (work 56) = []) :
    Runs (bumpFlow X (work 50) (work 59) (work 51) (work 56)) s
      (s[X ↦ ulist (digitsOf (liftStep a j).val)][work 59 ↦ []])
      (bumpAtTicks a j) := by
  have lt : (Exec.number r j).val < (digitsOf a.val).length := by
    rw [digitsOf,List.length_ofFn]
    exact (Exec.number r j).isLt
  have run := bumpFlow_exact (Cn := X) (Cn' := work 50) (N := work 59)
    (N' := work 51) (T := work 56) regs (digitsOf a.val) _ lt (s := s) digits t index u v
  rw [bump_digits] at run
  exact run

theorem bumpAtTicks_le (j : Alphabet r) :
    bumpAtTicks a j ≤ 2*(r*(2*M+3+1)+r+2)+r+2 := by
  have len := digitsSize (M := M) a.val (by simpa using a.property.le)
  rw [length_ulist,digitsOf,List.length_ofFn] at len
  have sum : (digitsOf a.val).sum ≤ M := Nat.le_of_add_le_add_right len
  have bound := (Exec.number r j).isLt.le
  have prefixBound : seekTicks (digitsOf a.val) (Exec.number r j).val ≤ r*(2*M+3+1)+r+2 := by
    apply (seekTicks_le _ _).trans
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 prefixBound) bound) 2

theorem bumpAt_runs {s : Store Reg} {X : Reg}
    (regs : [X,work 50,work 59,work 51,work 56].Nodup) (j : Alphabet r)
    (digits : s X = ulist (digitsOf a.val))
    (index : s (work 59) = unary (Exec.number r j).val)
    (t : s (work 50) = []) (u : s (work 51) = []) (v : s (work 56) = []) :
    RunsLE (bumpFlow X (work 50) (work 59) (work 51) (work 56)) s
      (s[X ↦ ulist (digitsOf (liftStep a j).val)][work 59 ↦ []])
      (2*(r*(2*M+3+1)+r+2)+r+2) :=
  (bumpAt_exact a regs j digits index t u v).le (bumpAtTicks_le a j)

theorem bumpRow_runs {s : Store Reg} (j : Alphabet r)
    (digits : s (work 54) = ulist (digitsOf a.val))
    (index : s (work 59) = unary (Exec.number r j).val)
    (t : s (work 50) = []) (u : s (work 51) = []) (v : s (work 56) = []) :
    RunsLE bumpRow s (s[work 54 ↦ ulist (digitsOf (liftStep a j).val)][work 59 ↦ []])
      (2*(r*(2*M+3+1)+r+2)+r+2) := by
  exact bumpAt_runs a (X := work 54) (by decide) j digits index t u v

end HasseCounting.Stack.SampleSweep.SystemTables
