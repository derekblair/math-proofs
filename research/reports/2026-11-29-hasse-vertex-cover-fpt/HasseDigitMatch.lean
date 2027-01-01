import HasseRowBranch

/-! Compare variable-length digit strings bit by bit. Both temporary
copies are discarded also on an early mismatch or a proper prefix. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {M r : ℕ}

private theorem run_delimiter {n m : ℕ} {xs ys : List Bool}
    (eq : unary n ++ false :: xs = unary m ++ false :: ys) : n = m ∧ xs = ys := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,(List.cons.inj (show false :: xs = false :: ys from eq)).2⟩
    | succ m => simp [unary_succ] at eq
  | succ n ih =>
    cases m with
    | zero => simp [unary_succ] at eq
    | succ m =>
      rw [unary_succ,unary_succ,List.cons_append,List.cons_append] at eq
      obtain ⟨he,ht⟩ := ih (m := m) (List.cons.inj eq).2
      exact ⟨congrArg Nat.succ he,ht⟩

theorem ulist_injective : Function.Injective ulist := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    cases ys with
    | nil => rfl
    | cons y ys => exact (ulist_ne_nil (List.cons_ne_nil y ys) eq.symm).elim
  | cons x xs ih =>
    intro ys eq
    cases ys with
    | nil => exact (ulist_ne_nil (List.cons_ne_nil x xs) eq).elim
    | cons y ys =>
      rw [ulist_cons,ulist_cons] at eq
      obtain ⟨rfl,h⟩ := run_delimiter eq
      rw [ih h]

def flag (s : Store Reg) (b : Bool) := s[work 52 ↦ b :: s (work 52)]

def pairBits (s : Store Reg) (xs ys : List Bool) := s[work 62 ↦ xs][work 61 ↦ ys]

def sameBit : Code Reg Bool :=
  .take (work 62) fun x => .take (work 61) fun y =>
    if x = y then
      if x.isSome then .jump true else .put (work 52) true (.jump false)
    else .put (work 52) false (.jump false)

def matchBits : Flow Reg :=
  .seq (.loop sameBit .nop) (.seq (dropAll (work 61)) (dropAll (work 62)))

private theorem sameBit_step (s : Store Reg) (xs ys : List Bool) :
    execute sameBit (pairBits s xs ys) =
      if xs.head? = ys.head? then
        if xs.head?.isSome then (some true,pairBits s xs.tail ys.tail)
        else (some false,flag (pairBits s xs.tail ys.tail) true)
      else (some false,flag (pairBits s xs.tail ys.tail) false) := by
  have e : (pairBits s xs ys)[work 62 ↦ xs.tail][work 61 ↦ ys.tail] =
      pairBits s xs.tail ys.tail := by
    funext k
    by_cases h : k = work 62
    · subst k; rfl
    by_cases g : k = work 61
    · subst k; rfl
    simp [pairBits,h,g]
  have left : pairBits s xs ys (work 62) = xs := rfl
  have right : (pairBits s xs ys)[work 62 ↦ xs.tail] (work 61) = ys := rfl
  simp only [sameBit,execute,left,right,e]
  split_ifs <;> rfl

/-- The loop continues once per shared bit. Its last comparison pops
one further bit from each nonempty suffix, even on a mismatch. -/
def sharedBits : List Bool → List Bool → ℕ
  | bit :: xs, other :: ys => if bit = other then sharedBits xs ys + 1 else 0
  | _, _ => 0

def matchBitsTicks (xs ys : List Bool) :=
  let n := sharedBits xs ys + 1
  n + (ys.length - n + 1 + (xs.length - n + 1))

theorem matchBitsTicks_le (xs ys : List Bool) :
    matchBitsTicks xs ys ≤ xs.length+1 + (ys.length+1 + (xs.length+1)) := by
  have le : sharedBits xs ys ≤ xs.length := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [sharedBits]
    | cons bit xs ih =>
      cases ys with
      | nil => simp [sharedBits]
      | cons other ys =>
        have := ih ys
        rw [sharedBits,List.length_cons]
        split <;> omega
  simp only [matchBitsTicks]
  omega

private theorem matchLoop_exact (s : Store Reg) (xs ys : List Bool) :
    ∃ us vs : List Bool,
      us.length = xs.length - (sharedBits xs ys + 1) ∧
      vs.length = ys.length - (sharedBits xs ys + 1) ∧
      Runs (.loop sameBit .nop) (pairBits s xs ys)
        (flag (pairBits s us vs) (decide (xs = ys))) (sharedBits xs ys + 1) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],[],rfl,rfl,.exit (by simp [sameBit_step])⟩
    | cons bit ys =>
      exact ⟨[],ys,rfl,by simp [sharedBits],.exit (by simp [sameBit_step])⟩
  | cons bit xs ih =>
    cases ys with
    | nil =>
      exact ⟨xs,[],by simp [sharedBits],rfl,.exit (by simp [sameBit_step])⟩
    | cons other ys =>
      by_cases h : bit = other
      · subst other
        obtain ⟨us,vs,hu,hv,run⟩ := ih ys
        have test : execute sameBit (pairBits s (bit::xs) (bit::ys)) = (some true,pairBits s xs ys) := by
          simp [sameBit_step]
        have eq : decide (bit::xs = bit::ys) = decide (xs = ys) :=
          decide_eq_decide.mpr (by simp)
        rw [sharedBits,ite_eq_left rfl,eq,List.length_cons,List.length_cons]
        exact ⟨us,vs,by omega,by omega,(Runs.again test Runs.nop run).congr rfl (by omega)⟩
      · have test : execute sameBit (pairBits s (bit::xs) (other::ys)) =
            (some false,flag (pairBits s xs ys) false) := by simp [sameBit_step,h]
        rw [sharedBits,ite_eq_right h,decide_eq_false (by simp [h] : bit::xs ≠ other::ys)]
        exact ⟨xs,ys,by simp,by simp,.exit test⟩

theorem matchBits_exact (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (xs ys : List Bool) :
    Runs matchBits (pairBits s xs ys) (flag s (decide (xs = ys))) (matchBitsTicks xs ys) := by
  obtain ⟨us,vs,hu,hv,run⟩ := matchLoop_exact s xs ys
  let v := flag (pairBits s us vs) (decide (xs = ys))
  have first := dropAll_eq (A := work 61) vs (s := v) rfl
  have second := dropAll_eq (A := work 62) us (s := v[work 61 ↦ []]) rfl
  refine (run.seq (first.seq second)).congr ?_ (by rw [hu,hv]; rfl)
  funext reg
  by_cases ha : reg = work 61
  · subst reg; exact a0.symm
  by_cases hb : reg = work 62
  · subst reg; exact b0.symm
  simp [v,flag,pairBits,Function.update_apply,ha,hb]

theorem matchBits_runs (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (xs ys : List Bool) :
    RunsLE matchBits (pairBits s xs ys) (flag s (decide (xs = ys)))
      (xs.length+1 + (ys.length+1 + (xs.length+1))) :=
  (matchBits_exact a0 b0 xs ys).le (matchBitsTicks_le xs ys)

theorem selectFlag_exact {b : Bool} {yes no : Flow Reg} {u : Store Reg} {cost : ℕ}
    (run : Runs (if b then yes else no) s u cost) :
    Runs (.test (popCode (work 52)) yes no) (flag s b) u (cost+1) := by
  have test : execute (popCode (work 52)) (flag s b) = (some b,s) := by simp [flag,popCode,execute]
  cases b with
  | true => exact .yes test run
  | false => exact .no test run

theorem selectFlag {b : Bool} {yes no : Flow Reg} {u : Store Reg} {cost : ℕ}
    (run : RunsLE (if b then yes else no) s u cost) :
    RunsLE (.test (popCode (work 52)) yes no) (flag s b) u (cost+1) := by
  obtain ⟨n,le,steps⟩ := run
  exact (selectFlag_exact steps).le (Nat.add_le_add_right le 1)

end HasseCounting.Stack.SampleSweep.SystemTables
