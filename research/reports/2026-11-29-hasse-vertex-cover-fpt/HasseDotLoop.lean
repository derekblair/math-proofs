import HasseDotTerm

/-! Descend through the slots exactly once. After j iterations the
accumulator holds the sum over the last j slots, modulo the word width. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M w h t p : ℕ} {m : Fin M → ℕ} {x : Fin M → ℤ} {s : Store Reg}

theorem Inputs.counters (u : Inputs s w h t p m x) (q j : ℕ) :
    Inputs (s[work 10 ↦ unary q][work 9 ↦ unary j]) w h t p m x := by
  have a := u.ports.update (k := work 10) (by simp) (unary q)
  exact ⟨a.update (k := work 9) (by simp) _,u.column,u.coreSize,u.pointWord,u.slots,
    u.bank,u.src,u.divisor,u.saved⟩

theorem Inputs.acc (u : Inputs s w h t p m x) (y : ℤ) :
    Inputs (s[total ↦ enc (w+1) y]) w h t p m x :=
  ⟨u.ports.update (k := total) (by simp) _,u.column,u.coreSize,u.pointWord,u.slots,
    u.bank,u.src,u.divisor,u.saved⟩

def sumSlots : Flow Reg := times (work 10) (work 9) step

def sumCost (w h M p S : ℕ) := M * (stepCost w h M p S + 1) + M + 2

def value (h t p : ℕ) (m : Fin M → ℕ) (x : Fin M → ℤ) (k : Fin M) : ℤ :=
  (m k : ℤ) * sampleEntry h t k.val p * x k

/-- Visit j uses slot M-j-1. The counters have already moved by
the time the entry and multiplicity readers use this index. -/
def iterationTicks (w h p : ℕ) (m : Fin M → ℕ) (j : ℕ) :=
  if hj : j < M then stepTicks w h p m ⟨M-j-1,by omega⟩ else 0

def sumTicks (w h p : ℕ) (m : Fin M → ℕ) :=
  (∑ j ∈ Finset.range M, (iterationTicks w h p m j + 1)) + M + 2

theorem sumTicks_le (w h p : ℕ) (m : Fin M → ℕ) :
    sumTicks w h p m ≤ sumCost w h M p (List.ofFn m).sum := by
  let cap := stepCost w h M p (List.ofFn m).sum
  have bound : (∑ j ∈ Finset.range M, (iterationTicks w h p m j + 1)) ≤
      ∑ _j ∈ Finset.range M, (cap + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    rw [iterationTicks,dite_eq_left lt]
    let k : Fin M := ⟨M-j-1,by omega⟩
    exact Nat.add_le_add_right ((stepTicks_le w h p m k).trans
      (stepCost_mono w h p _ k.isLt.le)) 1
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  exact Nat.add_le_add_right (Nat.add_le_add_right bound M) 2

theorem sumSlots_exact (u : Inputs s w h t p m x) (hm : M ≤ 2*h+2)
    (bound : s (work 10) = unary M) (spare : s (work 9) = []) :
    Runs sumSlots (s[total ↦ enc (w+1) 0])
      (s[total ↦ enc (w+1) (∑ k, value h t p m x k)])
      (sumTicks w h p m) := by
  let f := fun i : ℕ => if hi : i < M then value h t p m x ⟨i,hi⟩ else 0
  let first := fun i : ℕ => ∑ q ∈ Finset.range i, f q
  let acc := fun j : ℕ => first M - first (M-j)
  have start : acc 0 = 0 := by simp [acc]
  have finish : acc M = ∑ k, value h t p m x k := by
    simp only [acc,first,Nat.sub_self,Finset.range_zero,Finset.sum_empty,sub_zero]
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [f]
  let S := fun j : ℕ =>
    s[total ↦ enc (w+1) (acc j)][work 10 ↦ unary (M-j)][work 9 ↦ unary j]
  have body (j : ℕ) (hj : j < M) :
      Runs step ((S j)[work 10 ↦ unary (M-j-1)][work 9 ↦ unary (j+1)])
        (S (j+1)) (iterationTicks w h p m j) := by
    let k : Fin M := ⟨M-j-1,by omega⟩
    have next : acc j + value h t p m x k = acc (j+1) := by
      have e : first (M-j) = first k.val + value h t p m x k := by
        have a : M-j = k.val + 1 := by dsimp [k]; omega
        rw [a]
        unfold first
        rw [Finset.sum_range_succ]
        simp [f]
      have b : M-(j+1) = k.val := by dsimp [k]; omega
      unfold acc
      rw [e,b]
      ring
    have v := (((u.acc (acc j)).counters (M-j) j).counters (M-j-1) (j+1))
    have run := step_exact v k (k.isLt.trans_le hm) rfl (acc j) rfl
    rw [iterationTicks,dite_eq_left hj]
    refine run.congr ?_ rfl
    change (S j)[work 10 ↦ unary (M-j-1)][work 9 ↦ unary (j+1)]
      [total ↦ enc (w+1) (acc j + value h t p m x k)] = S (j+1)
    rw [next]
    funext i
    by_cases h10 : i = work 10
    · subst i
      change unary (M-j-1) = unary (M-(j+1))
      rw [Nat.sub_sub]
    by_cases h9 : i = work 9
    · subst i; rfl
    by_cases ht : i = total
    · subst i; rfl
    simp [S,Function.update_apply,h10,h9,ht]
  have loop := Grid.times_loop_exact (I := work 10) (I' := work 9) (p := step)
    (by decide) M S (iterationTicks w h p m) (fun _ _ => rfl) (fun _ _ => rfl) body
  have init : S 0 = s[total ↦ enc (w+1) 0] := by
    simp only [S,start,Nat.sub_zero,unary_zero]
    funext i
    by_cases h10 : i = work 10
    · subst i; exact bound.symm
    by_cases h9 : i = work 9
    · subst i; exact spare.symm
    simp [Function.update_apply,h10,h9]
  rw [init] at loop
  refine loop.congr ?_ rfl
  simp only [S,finish]
  funext i
  by_cases h10 : i = work 10
  · subst i; exact bound.symm
  by_cases h9 : i = work 9
  · subst i; exact spare.symm
  simp [Function.update_apply,h10,h9]

theorem sumSlots_runs (u : Inputs s w h t p m x) (hm : M ≤ 2*h+2)
    (bound : s (work 10) = unary M) (spare : s (work 9) = []) :
    RunsLE sumSlots (s[total ↦ enc (w+1) 0])
      (s[total ↦ enc (w+1) (∑ k, value h t p m x k)])
      (sumCost w h M p (List.ofFn m).sum) := by
  exact (sumSlots_exact u hm bound spare).le (sumTicks_le w h p m)

def program : Flow Reg :=
  .seq (zeroWord pw tmp total) (.seq sumSlots (moveWord total a tmp))

def cost (w h M p S : ℕ) := 3*(w+1)+2 + (sumCost w h M p S + (2*(w+1)+2))

/-- Independent of the point, bank words and accumulator values. -/
def ticks (w h p : ℕ) (m : Fin M → ℕ) :=
  3*(w+1)+2 + (sumTicks w h p m + (2*(w+1)+2))

theorem ticks_le (w h p : ℕ) (m : Fin M → ℕ) :
    ticks w h p m ≤ cost w h M p (List.ofFn m).sum :=
  Nat.add_le_add le_rfl (Nat.add_le_add (sumTicks_le w h p m) le_rfl)

theorem program_exact (u : Inputs s w h t p m x) (hm : M ≤ 2*h+2)
    (bound : s (work 10) = unary M) (spare : s (work 9) = []) (empty : s total = []) :
    Runs program s (s[a ↦ enc (w+1) (∑ k, value h t p m x k)])
      (ticks w h p m) := by
  have r1 := zeroWord_runs (W := pw) (W' := tmp) (A := total)
    (by decide) (w+1) u.ports.width u.ports.temp
  rw [empty,List.append_nil,← enc_zero] at r1
  have r2 := sumSlots_exact u hm bound spare
  let y := ∑ k, value h t p m x k
  let v := s[total ↦ enc (w+1) y]
  have r3 := moveWord_runs (A := total) (B := a) (T := tmp)
    (by decide) (enc (w+1) y) (s := v) rfl u.ports.temp
  rw [enc_length,show v a = [] from u.ports.clear a (by decide),List.append_nil] at r3
  have eq : v[total ↦ []] = s := by
    unfold v
    rw [Function.update_idem,← empty,Function.update_eq_self]
  rw [eq] at r3
  exact r1.seq (r2.seq r3)

theorem program_runs (u : Inputs s w h t p m x) (hm : M ≤ 2*h+2)
    (bound : s (work 10) = unary M) (spare : s (work 9) = []) (empty : s total = []) :
    RunsLE program s (s[a ↦ enc (w+1) (∑ k, value h t p m x k)])
      (cost w h M p (List.ofFn m).sum) := by
  exact (program_exact u hm bound spare empty).le (ticks_le w h p m)

end HasseCounting.Stack.SampleSweep.Dot
