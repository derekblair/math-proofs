import HasseReplaceBank

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r W cost : ℕ} {kernel : Flow Reg} {s : Store Reg}

def levelBits (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ) :=
  cellWords W (bankValues f (bankOrder M r ((M+1)^r)))

def bankLength (M r W : ℕ) := (bankOrder M r ((M+1)^r)).length * M * W

theorem levelBits_length (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ) :
    (levelBits W f).length = bankLength M r W := by
  rw [levelBits,cellWords_size,bankSize,bankLength]

/-- The body sees the current level on 37 and the remaining iterations
after this one on 36. Register 25 has an arbitrary suspended suffix. -/
def atLevel (s : Store Reg) (W : ℕ) (f : ℕ → (Alphabet r → ℕ) → Fin M → ℤ)
    (l left : ℕ) :=
  s[work 25 ↦ levelBits W (f l) ++ s (work 25)][work 36 ↦ unary left][work 37 ↦ unary l]

def levelLoop (kernel : Flow Reg) : Flow Reg :=
  .loop (unitTop (work 36)) (.seq (bankSweep (emitBlock kernel))
    (.seq replaceBank (put (work 37) true)))

def levelCost (M r W cost : ℕ) :=
  sweepTime M r (emitCost M W cost) + (3*bankLength M r W+2+1) + 1

def visitCell (v : Store Reg) (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (j : ℕ) (k : Fin M) :=
  let t := visiting (nextPrefix v W f j) (tuple M r j)
  (pendingBlock t W (f (roundOffset M r j)) (k.val+1))[work 34 ↦ unary k.val]

theorem levelLoop_runs (f : ℕ → (Alphabet r → ℕ) → Fin M → ℤ)
    (h : SweepReady M r s) (e : EmitReady s M W) (empty : s (work 26) = [])
    (l left : ℕ)
    (solve : ∀ i t, l ≤ i → i+t+1 = l+left → ∀ j < (M+1)^r,
      deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      let u := visitCell (atLevel s W f i t) W (f (i+1)) j k
      RunsLE kernel u (u[total ↦ enc W (f (i+1) (roundOffset M r j) k)]) cost) :
    RunsLE (levelLoop kernel) (atLevel s W f l left) (atLevel s W f (l+left) 0)
      (left * levelCost M r W cost + 1) := by
  induction left generalizing l with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    apply RunsLE.exit
    have eq : atLevel s W f l 0 (work 36) = [] := rfl
    simp [unitTop,execute,eq] <;> rw [← eq,Function.update_eq_self]
  | succ t ih =>
    let v := atLevel s W f l t
    have test : execute (unitTop (work 36)) (atLevel s W f l (t+1)) = (some true,v) := by
      have top : atLevel s W f l (t+1) (work 36) = true :: unary t := unary_succ t
      simp only [unitTop,execute,top,List.head?_cons,List.tail_cons]
      congr 1
      funext q
      by_cases hq : q = work 36
      · subst q; rfl
      simp [v,atLevel,Function.update_apply,hq]
    have ready : SweepReady M r v := by
      refine ⟨h.empty,h.bound,h.count,?_⟩
      intro i lo hi
      have a : i ≠ 25 := by omega
      have b : i ≠ 36 := by omega
      have d : i ≠ 37 := by omega
      simp [v,atLevel,a,b,d,h.scratch i lo hi]
    have emit : EmitReady v M W :=
      ⟨e.slots,e.counter,e.spare,e.width,e.temp,e.scratch,e.result⟩
    have sweep := emitBank_runs (f (l+1)) ready emit (solve l t le_rfl (by omega))
    let u := nextPrefix v W (f (l+1)) ((M+1)^r)
    have now : u (work 26) = levelBits W (f (l+1)) := by
      change levelBits W (f (l+1)) ++ s (work 26) = _
      rw [empty,List.append_nil]
    have mv := replaceBank_runs (levelBits W (f (l+1))) (levelBits W (f l)) (s (work 25))
      (by rw [levelBits_length,levelBits_length]) (s := u) now rfl e.temp
    rw [levelBits_length] at mv
    let z := u[work 26 ↦ List.nil][work 25 ↦ levelBits W (f (l+1)) ++ s (work 25)]
    have step : Runs (put (work 37) true) z (atLevel s W f (l+1) t) 1 := by
      refine (put_runs _ _ z).congr ?_ rfl
      have eq : z (work 37) = unary l := rfl
      rw [eq,← unary_succ]
      funext q
      by_cases hq : q = work 26
      · subst q; simp [z,u,v,nextPrefix,atLevel,empty]
      simp [z,u,v,nextPrefix,atLevel,Function.update_apply,hq]
      <;> split_ifs <;> simp_all
    have rest := ih (l+1) (fun i a hi ha => solve i a (by omega) (by omega))
    rw [show l+1+t = l+(t+1) by omega] at rest
    refine (RunsLE.again test (sweep.seq ((mv.seq step).le le_rfl)) rest).mono ?_
    rw [Nat.succ_mul]
    unfold levelCost
    omega

end HasseCounting.Stack.SampleSweep
