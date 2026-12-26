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
    simp [pairBits,Function.update_apply,h,g]
  have left : pairBits s xs ys (work 62) = xs := rfl
  have right : (pairBits s xs ys)[work 62 ↦ xs.tail] (work 61) = ys := rfl
  simp only [sameBit,execute,left,right,e]
  split_ifs <;> rfl

private theorem matchLoop_runs (s : Store Reg) (xs ys : List Bool) :
    ∃ us vs : List Bool, us.length ≤ xs.length ∧ vs.length ≤ ys.length ∧
      RunsLE (.loop sameBit .nop) (pairBits s xs ys)
        (flag (pairBits s us vs) (decide (xs = ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],[],le_rfl,le_rfl,.exit (by simp [sameBit_step])⟩
    | cons b ys =>
      exact ⟨[],ys,le_rfl,Nat.le_succ _,.exit (by simp [sameBit_step])⟩
  | cons b xs ih =>
    cases ys with
    | nil =>
      exact ⟨xs,[],Nat.le_succ _,le_rfl,
        (RunsLE.exit (by simp [sameBit_step])).mono (by omega)⟩
    | cons c ys =>
      by_cases h : b = c
      · subst c
        obtain ⟨us,vs,hu,hv,run⟩ := ih ys
        refine ⟨us,vs,hu.trans (Nat.le_succ _),hv.trans (Nat.le_succ _),?_⟩
        have test : execute sameBit (pairBits s (b::xs) (b::ys)) = (some true,pairBits s xs ys) := by
          simp [sameBit_step]
        have eq : decide (b::xs = b::ys) = decide (xs = ys) :=
          decide_eq_decide.mpr (by simp)
        rw [eq,List.length_cons]
        exact (RunsLE.again test (Runs.nop.le le_rfl) run).mono (by omega)
      · have test : execute sameBit (pairBits s (b::xs) (c::ys)) =
            (some false,flag (pairBits s xs ys) false) := by simp [sameBit_step,h]
        refine ⟨xs,ys,Nat.le_succ _,Nat.le_succ _,?_⟩
        rw [decide_eq_false (by simp [h] : b::xs ≠ c::ys)]
        exact (RunsLE.exit test).mono (by omega)

theorem matchBits_runs (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (xs ys : List Bool) :
    RunsLE matchBits (pairBits s xs ys) (flag s (decide (xs = ys)))
      (xs.length+1 + (ys.length+1 + (xs.length+1))) := by
  obtain ⟨us,vs,hu,hv,run⟩ := matchLoop_runs s xs ys
  let v := flag (pairBits s us vs) (decide (xs = ys))
  have first := dropAll_eq (A := work 61) vs (s := v) rfl
  have second := dropAll_eq (A := work 62) us (s := v[work 61 ↦ []]) rfl
  refine (run.seq ((first.seq second).le le_rfl)).congr rfl ?_ (by omega)
  funext b
  by_cases ha : b = work 61
  · subst b; exact a0.symm
  by_cases hb : b = work 62
  · subst b; exact b0.symm
  simp [v,flag,pairBits,Function.update_apply,ha,hb]

theorem selectFlag {b : Bool} {yes no : Flow Reg} {u : Store Reg} {cost : ℕ}
    (run : RunsLE (if b then yes else no) s u cost) :
    RunsLE (.test (popCode (work 52)) yes no) (flag s b) u (cost+1) := by
  have test : execute (popCode (work 52)) (flag s b) = (some b,s) := by simp [flag,popCode,execute]
  cases b with
  | true => exact .yes test run
  | false => exact .no test run

end HasseCounting.Stack.SampleSweep.SystemTables
