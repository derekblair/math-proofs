import HasseLevelLoop

/-! Reuse the offset filter as a record counter. No sentinel or encoded
bank size is needed, and no bits of a suspended caller are inspected. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith CoMoMRecursiveEvaluator
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r W : ℕ} {s : Store Reg}

private def trim (s : Store Reg) (X : Reg) (n : ℕ) :=
  s[X ↦ (s X).drop n]

private theorem trim_add (s : Store Reg) (X : Reg) (i j : ℕ) :
    trim (trim s X i) X j = trim s X (i+j) := by
  simp only [trim,Function.update_self,Function.update_idem,List.drop_drop]

private theorem trim_times {X I J : Reg} {p : Flow Reg} {n d c : ℕ}
    (xi : I ≠ X) (xj : J ≠ X) (ij : I ≠ J)
    (ai : p.Avoids I) (aj : p.Avoids J) (hi : s I = unary n) (hj : s J = [])
    (body : ∀ v : Store Reg, (∀ q, q ≠ X → v q = s q) → Runs p v (trim v X d) c) :
    Runs (Stack.times I J p) s (trim s X (n*d)) (n*(c+1)+n+2) := by
  let v := fun i => trim s X (i*d)
  have same (i : ℕ) (q : Reg) (hq : q ≠ X) : v i q = s q :=
    Function.update_of_ne hq _ _
  have eq (i : ℕ) : (v i)[I ↦ unary n][J ↦ []] = v i := by
    rw [← hi,← same i I xi,Function.update_eq_self,← hj,← same i J xj,
      Function.update_eq_self]
  have run := times_runs ij ai aj n v (fun _ => c) (by
    intro i _
    refine (body (v i) (same i)).congr ?_ rfl
    unfold v
    rw [trim_add,Nat.succ_mul])
  rw [eq,eq,show v 0 = s by simp [v,trim]] at run
  refine run.congr rfl ?_
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  omega

def discardWord (X : Reg) := Stack.times pw tmp (drop X)

private theorem discardWord_runs {X : Reg} (hx : pw ≠ X) (ht : tmp ≠ X)
    (hw : s pw = unary W) (hs : s tmp = []) :
    Runs (discardWord X) s (trim s X W) (W*(1+1)+W+2) := by
  have ax : (drop X).Avoids pw := by simp [drop,Flow.Avoids,Code.avoids,hx.symm]
  have at' : (drop X).Avoids tmp := by simp [drop,Flow.Avoids,Code.avoids,ht.symm]
  have run := trim_times (d := 1) (c := 1) hx ht (by decide) ax at' hw hs (by
    intro v _
    refine (drop_runs X v).congr ?_ rfl
    unfold trim
    have e : (v X).tail = (v X).drop 1 := by cases v X <;> rfl
    rw [e])
  rw [Nat.mul_one] at run
  exact run

def discardBlock := Stack.times (work 10) (work 12) (discardWord (work 25))

def discardCost (M W : ℕ) := M*(W*(1+1)+W+2+1)+M+2

private theorem discardBlock_runs (hm : s (work 10) = unary M) (hc : s (work 12) = [])
    (hw : s pw = unary W) (hs : s tmp = []) :
    Runs discardBlock s (trim s (work 25) (M*W)) (discardCost M W) := by
  refine trim_times (by decide) (by decide) (by decide) ?_ ?_ hm hc ?_
  · simp [discardWord,Stack.times,timesCode,moveAll,allCode,drop,Flow.Avoids,Code.avoids]
  · simp [discardWord,Stack.times,timesCode,moveAll,allCode,drop,Flow.Avoids,Code.avoids]
  · intro v same
    exact discardWord_runs (by decide) (by decide) ((same pw (by decide)).trans hw)
      ((same tmp (by decide)).trans hs)

theorem discardBank_exact (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (h : SweepReady M r s) (hw : s pw = unary W) (hs : s tmp = []) :
    Runs (bankSweep discardBlock)
      (s[work 25 ↦ levelBits W f ++ s (work 25)]) s
      (bankTicks M r (fun _ => discardCost M W)) := by
  let u := s[work 25 ↦ levelBits W f ++ s (work 25)]
  let n := fun j => (bankOrder M r j).length * (M*W)
  let v := fun j => trim u (work 25) (n j)
  have ready (j : ℕ) : SweepReady M r (v j) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 25 := by omega
    simp [v,trim,u,ne,h.scratch i lo hi]
  have start : v 0 = u := by simp [v,trim,n,bankOrder]
  have last : v ((M+1)^r) = s := by
    have len : n ((M+1)^r) = (levelBits W f).length := by
      rw [levelBits_length,bankLength,Nat.mul_assoc]
    simp only [v,trim,u,Function.update_self,Function.update_idem]
    rw [List.drop_left' len.symm,Function.update_eq_self]
  have run := bankSweep_exact (M := M) (r := r) (p := discardBlock)
    (c := fun _ => discardCost M W) v (fun j _ => ready j) ?_ ?_
  · rw [start,last] at run
    exact run
  · intro j _ ok
    let z := visiting (v j) (Odometer.tuple M r j)
    have step := discardBlock_runs (s := z) h.bound (h.scratch 12 (by decide) (by decide)) hw hs
    refine step.congr ?_ rfl
    have next : n (j+1) = n j + M*W := by
      simp only [n,bankOrder,ite_eq_left ok,List.length_cons,Nat.succ_mul]
    change trim (visiting (v j) (Odometer.tuple M r j)) (work 25) (M*W) = _
    unfold v
    rw [next,← trim_add]
    exact Function.update_comm (by decide : work 3 ≠ work 25) _ _ _
  · intro j _ bad
    simp [v,n,bankOrder,bad]

theorem discardBank_runs (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (h : SweepReady M r s) (hw : s pw = unary W) (hs : s tmp = []) :
    RunsLE (bankSweep discardBlock)
      (s[work 25 ↦ levelBits W f ++ s (work 25)]) s
      (sweepTime M r (discardCost M W)) :=
  (discardBank_exact f h hw hs).le (bankTicks_le fun _ _ _ => le_rfl)

/-- A scalar was deposited before the bank was built. Its value is not
needed by the positive branch, but its caller's scalar records survive. -/
theorem discardScalar_exact (x : ℤ) (hw : s pw = unary W) (hs : s tmp = []) :
    Runs (discardWord (work 24)) (s[work 24 ↦ enc W x ++ s (work 24)]) s
      (W*(1+1)+W+2) := by
  refine (discardWord_runs (s := s[work 24 ↦ enc W x ++ s (work 24)])
    (X := work 24) (by decide) (by decide) hw hs).congr ?_ rfl
  simp only [trim,Function.update_self,Function.update_idem]
  rw [List.drop_left' (enc_length W x),Function.update_eq_self]

theorem discardScalar_runs (x : ℤ) (hw : s pw = unary W) (hs : s tmp = []) :
    RunsLE (discardWord (work 24)) (s[work 24 ↦ enc W x ++ s (work 24)]) s
      (W*(1+1)+W+2) :=
  (discardScalar_exact x hw hs).le le_rfl

end HasseCounting.Stack.SampleSweep
