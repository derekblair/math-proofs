import HasseResumeOffsets

namespace HasseCounting.Stack.SampleSweep
open Reg Odometer Routines CoMoMContraction
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def enterOffset (body : Flow Reg) := Flow.seq seekOffset body

/-- Installed after the final slot return. The body can yield directly to
the recursive dispatcher, so the flow contains no syntactic recursion. -/
def resumeOffset (body finish : Flow Reg) := Flow.seq advanceDigit
  (.test (running (work 14)) (enterOffset body) (.seq (dropAll (work 3)) finish))

def startOffsets (body : Flow Reg) := Flow.seq
  (Odometer.start (work 3) (work 12) (work 10) (work 13) (work 11)) (enterOffset body)

variable {M r n c : ℕ} {next : Bool → Flow Reg} {s t : Store Reg} {body finish : Flow Reg}

theorem ThenLoop.prepend {p q : Flow Reg} {u : Store Reg} (a : RunsLE p s u c)
    (b : ThenLoop next q u t n) : ThenLoop next (.seq p q) s t (c+n) := by
  obtain ⟨v,x,y,h,run,seg⟩ := b
  exact ⟨_,_,_,by omega,a.seq run,seg⟩

theorem ThenLoop.weaken (a : ThenLoop next body s t c) (le : c ≤ n) :
    ThenLoop next body s t n := by
  obtain ⟨v,x,y,h,run,seg⟩ := a
  exact ⟨_,_,_,h.trans le,run,seg⟩

def offsetCharge (M r c : ℕ) := offsetScanCost M r + c + 1

theorem traverseOffsets (v : ℕ → Store Reg)
    (ready : ∀ i ≤ (M+1)^r, SweepReady M r (v i))
    (skip : ∀ i < (M+1)^r, ¬ deg (roundOffset M r i) ≤ M → v (i+1) = v i)
    (visit : ∀ i < (M+1)^r, deg (roundOffset M r i) ≤ M → ∀ b,
      ThenLoop next (resumeOffset body finish) (atDigit (v (i+1)) M r i) t b →
      ThenLoop next body (atDigit (v i) M r i) t (c+b))
    (done : ThenLoop next finish (v ((M+1)^r)) t n) :
    ThenLoop next (startOffsets body) (v 0) t
      ((2*r+2+(r*(2*M+4)+1)) + ((M+1)^r*offsetCharge M r c + (r*M+r+1+n))) := by
  let N := (M+1)^r
  let C := offsetCharge M r c
  let tail := r*M+r+1+n
  have loop (j : ℕ) (hj : j < N) :
      ThenLoop next (enterOffset body) (atDigit (v j) M r j) t ((N-j)*C+tail) := by
    generalize hf : N-j = fuel
    induction fuel using Nat.strong_induction_on generalizing j with
    | h fuel ih =>
      obtain ⟨k,hjk,hk,ok,seek⟩ := seek_runs v ready skip hj
      change k < N at hk
      have h := ready (k+1) hk
      have d := advance_runs h hk
      have cont : ThenLoop next (resumeOffset body finish) (atDigit (v (k+1)) M r k) t
          (digitCost M r + (((N-(k+1))*C+tail)+1)) := by
        apply ThenLoop.prepend d
        by_cases more : k+1 < N
        · rw [ite_eq_left more]
          have e : execute (running (work 14)) (atDigit (v (k+1)) M r (k+1)) =
              (some true,atDigit (v (k+1)) M r (k+1)) := by
            have he : atDigit (v (k+1)) M r (k+1) (work 14) = [] :=
              h.scratch 14 (by decide) (by decide)
            simp [running,execute,he]
          obtain ⟨u,a,b,le,run,seg⟩ := ih (N-(k+1)) (by omega) (k+1) more rfl
          exact ⟨_,_,_,by omega,RunsLE.yes e run,seg⟩
        · rw [ite_eq_right more]
          have last : k+1 = N := by omega
          rw [last,Nat.sub_self,Nat.zero_mul,Nat.zero_add]
          have e : execute (running (work 14)) ((atDigit (v N) M r 0)[work 14 ↦ [true]]) =
              (some false,atDigit (v N) M r 0) := by
            have he := (ready N le_rfl).scratch 14 (by decide) (by decide)
            simp [running,execute,atDigit,visiting,← he]
          have drop := dropAll_eq (A := work 3) (ulist (tuple M r 0))
            (s := atDigit (v N) M r 0) rfl
          have eq : (atDigit (v N) M r 0)[work 3 ↦ []] = v N := by
            simp [atDigit,visiting,← (ready N le_rfl).empty]
          rw [eq,length_ulist,length_unrank] at drop
          obtain ⟨u,a,b,le,run,seg⟩ := done
          have := sum_tuple_le M r 0
          exact ⟨_,_,_,by unfold tail; omega,RunsLE.no e ((drop.le le_rfl).seq run),seg⟩
      refine (ThenLoop.prepend seek (visit k hk ok _ cont)).weaken ?_
      rw [show fuel = (k-j)+1+(N-(k+1)) by omega,Nat.add_mul,Nat.succ_mul]
      have bd := Nat.mul_le_mul_left (k-j)
        (show offsetScanCost M r ≤ C by unfold C offsetCharge; omega)
      unfold C offsetCharge offsetScanCost at *
      omega
  have h := ready 0 (Nat.zero_le _)
  have a := start_runs (D := work 3) (E := work 12) (B := work 10)
    (T := work 13) (F := work 14) (M := work 11)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩ (by decide) (by decide) (Nat.succ_pos M) r (s := v 0)
    h.count (h.scratch 12 (by decide) (by decide)) h.bound (h.scratch 13 (by decide) (by decide))
  rw [h.empty,List.append_nil] at a
  exact ThenLoop.prepend (a.le le_rfl) (loop 0 (pow_pos (Nat.succ_pos M) r))

end HasseCounting.Stack.SampleSweep
