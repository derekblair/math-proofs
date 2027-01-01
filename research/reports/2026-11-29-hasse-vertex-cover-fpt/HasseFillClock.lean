import HasseSlotClock
import HasseBankFrame

/-! Unlike a successor sweep, a fill can leave the odometer to
run a child. Count through the next accepted candidate and charge
the remaining suffix to the continuation after the last slot. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open Reg Odometer Routines CoMoMContraction CoMoMRecursiveEvaluator
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def fillTicks (M r : ℕ) (c : ℕ → ℕ) :=
  (2*r+2+(r*(2*M+4)+1)) + fillPrefix M r c ((M+1)^r) + ((tuple M r 0).sum+r+1)

variable {M r n w : ℕ} {next : Bool → Flow Reg} {t : Store Reg} {body finish : Flow Reg}

theorem offsets_exact (c : ℕ → ℕ) (v : ℕ → Store Reg)
    (ready : ∀ i ≤ (M+1)^r, SweepReady M r (v i))
    (skip : ∀ i < (M+1)^r, ¬ deg (roundOffset M r i) ≤ M → v (i+1) = v i)
    (visit : ∀ i < (M+1)^r, deg (roundOffset M r i) ≤ M → ∀ b,
      Then next (resumeOffset body finish) (atDigit (v (i+1)) M r i) t b →
      Then next body (atDigit (v i) M r i) t (c i+b))
    (done : Then next finish (v ((M+1)^r)) t n) :
    Then next (startOffsets body) (v 0) t (fillTicks M r c + n) := by
  let N := (M+1)^r
  let total := fillPrefix M r c N + ((tuple M r 0).sum+r+1) + n
  have loop (j : ℕ) (hj : j < N) :
      ∃ b, Then next (enterOffset body) (atDigit (v j) M r j) t b ∧
        fillPrefix M r c j + b = total := by
    generalize hf : N-j = fuel
    induction fuel using Nat.strong_induction_on generalizing j with
    | h fuel ih =>
      obtain ⟨k,a,hjk,hk,ok,seek,price,_⟩ := seekOffset_exact v ready skip hj c
      change k < N at hk
      have h := ready (k+1) hk
      have d := advance_exact h hk
      have cont : ∃ b, Then next (resumeOffset body finish) (atDigit (v (k+1)) M r k) t
          (decrementTicks (M+1) (tuple M r k) + (b+1)) ∧
          fillPrefix M r c (k+1) + b = total := by
        by_cases more : k+1 < N
        · rw [ite_eq_left more] at d
          have e : execute (running (work 14)) (atDigit (v (k+1)) M r (k+1)) =
              (some true,atDigit (v (k+1)) M r (k+1)) := by
            have he : atDigit (v (k+1)) M r (k+1) (work 14) = [] :=
              h.scratch 14 (by decide) (by decide)
            simp [running,execute,he]
          obtain ⟨b,⟨u,x,y,eq,run,seg⟩,sum⟩ := ih (N-(k+1)) (by omega) (k+1) more rfl
          refine ⟨b,?_,sum⟩
          apply Then.prepend d
          exact ⟨u,x+1,y,by omega,Runs.yes e run,seg⟩
        · rw [ite_eq_right more] at d
          have last : k+1 = N := by omega
          have e : execute (running (work 14)) ((atDigit (v N) M r 0)[work 14 ↦ [true]]) =
              (some false,atDigit (v N) M r 0) := by
            have he := (ready N le_rfl).scratch 14 (by decide) (by decide)
            simp [running,execute,atDigit,visiting,← he]
          have drop := dropAll_eq (A := work 3) (ulist (tuple M r 0))
            (s := atDigit (v N) M r 0) rfl
          have eq : (atDigit (v N) M r 0)[work 3 ↦ []] = v N := by
            simp [atDigit,visiting,← (ready N le_rfl).empty]
          rw [eq,length_ulist,length_unrank] at drop
          obtain ⟨u,x,y,add,run,seg⟩ := Then.prepend drop done
          refine ⟨(tuple M r 0).sum+r+1+n,?_,by rw [last]; unfold total; omega⟩
          apply Then.prepend d
          rw [last]
          exact ⟨u,x+1,y,by omega,Runs.no e run,seg⟩
      obtain ⟨b,rest,eq⟩ := cont
      exact ⟨_,Then.prepend seek (visit k hk ok _ rest),by omega⟩
  obtain ⟨b,run,eq⟩ := loop 0 (pow_pos (Nat.succ_pos M) r)
  have h := ready 0 (Nat.zero_le _)
  have a := start_runs (D := work 3) (E := work 12) (B := work 10)
    (T := work 13) (F := work 14) (M := work 11)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩ (by decide) (by decide) (Nat.succ_pos M) r (s := v 0)
    h.count (h.scratch 12 (by decide) (by decide)) h.bound (h.scratch 13 (by decide) (by decide))
  rw [h.empty,List.append_nil] at a
  have first : fillPrefix M r c 0 = 0 := by simp [fillPrefix]
  rw [first,Nat.zero_add] at eq
  refine (Then.prepend a run).congr ?_
  rw [eq]
  unfold fillTicks total N
  rw [Nat.succ_sub_one]
  omega

/-- Subtract the tuple, park it, perform the slot calls, recall it
and add it back. The bank still belongs to the caller on return. -/
def blockTicks (w r : ℕ) (m : Fin M → ℕ) (c : ℕ → Fin M → ℕ) (j : ℕ) :=
  let xs := tuple M r j
  2*shiftCost w r xs.sum + (2*(xs.sum+r)+2) + slotTicks m (c j) + 2*seekTicks xs r

def slotInput (v : Store Reg) (m : Fin M → ℕ) (D : Fin M → Alphabet r → ℚ)
    (p : Alphabet r → ℤ) (w : ℕ) (k : Fin M) :=
  calledSlot (collected v m D p w (k.val+1)) m (v (work 5)) (v (work 21)) k

theorem build_exact (s : Store Reg) (m : Fin M → ℕ) (D : Fin M → Alphabet r → ℚ)
    (p : Alphabet r → ℤ) (pos : 0 < M) (code : next true = resumeBank finish)
    (layout : BankFrame w m p s) (reserve : ∀ i, -2^w + ((r:ℤ)+1)*M ≤ p i)
    (c : ℕ → Fin M → ℕ)
    (child : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      let q := shiftedP M p j
      let u := slotInput (blockFrame s m D p w j) m D q w k
      Child next true u (stored u true w (Exec.point r D (VertexCoverMoments.bump m k) q).num)
        (c j k))
    (done : Then next finish (filled s m D p w ((M+1)^r)) t n) :
    Then next beginBank s t (fillTicks M r (blockTicks w r m c) + n) := by
  have first : filled s m D p w 0 = s := by simp [filled,bankOrder,bankValues,cellWords]
  rw [← first]
  let f := filled s m D p w
  have ready (j : ℕ) (_ : j ≤ (M+1)^r) : SweepReady M r (f j) := (layout.fill D j).sweep
  refine offsets_exact (body := openBlock (startSlots .nop)) (blockTicks w r m c) f ready ?_ ?_ done
  · intro j _ bad
    simp [f,filled,bankOrder,bad]
  intro j hj ok budget rest
  obtain ⟨start,stop,d,b⟩ := shiftPair p f ready (fun i _ => (layout.fill D i).clean)
    (fun _ _ => layout.call.target) j hj
  let xs := tuple M r j
  let v := blockFrame s m D p w j
  let q := shiftedP M p j
  let u := collected v m D q w 0
  have after : Then next (closeBlock (startSlots .nop) finish)
      (parked (shifted (filled s m D p w (j+1)) w p (roundOffset M r j)) xs) t
      (2*seekTicks xs r + (shiftCost w r (deg (roundOffset M r j)) + budget)) :=
    Then.prepend (recall_exact stop xs (length_unrank _ _ _)) (Then.prepend b rest)
  rw [filled_step s m D p w j ok] at after
  have eq : slotState (v[work 21 ↦ v (work 21)]) M (List.ofFn m) (v (work 5)) 0 = v :=
    (layout.block reserve D j ok).normalize
  have same : slotState (u[work 21 ↦ v (work 21)]) M (List.ofFn m) (v (work 5)) 0 = u := by
    funext x
    by_cases hx : x = work 25
    · subst x; rfl
    · simpa only [u,collected,slotState,Function.update_apply,hx,ite_false] using congrFun eq x
  change Then next (closeBlock (startSlots .nop) finish) u t _ at after
  rw [← same] at after
  have calls := slots_exact v m (v (work 5)) (v (work 21)) D q (w := w)
    (entry := .nop) (finish := closeBlock (startSlots .nop) finish)
    (by omega) code (c j) (child j hj ok) after
  rw [eq] at calls
  have before := Then.prepend d (Then.prepend (park_runs start xs) calls)
  refine before.congr ?_
  unfold blockTicks
  dsimp only [xs]
  rw [roundDegree,length_unrank]
  omega

end HasseCounting.Stack.SampleSweep.Clock
