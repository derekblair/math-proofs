import HasseSuccessorBank

/-! Replace just the current frame's records. The new bank doubles as a
counter for dropping the old prefix, even when those bits contain zeros. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

private def peelBank : Flow Reg :=
  .loop (allCode (work 26) tmp) (drop (work 25))

def replaceBank : Flow Reg := .seq peelBank (moveAll tmp (work 25))

private theorem peelBank_runs (x y tail : List Bool) (len : x.length = y.length)
    {s : Store Reg} (hx : s (work 26) = x) (hy : s (work 25) = y ++ tail) :
    Runs peelBank s (s[work 26 ↦ []][work 25 ↦ tail][tmp ↦ x.reverse ++ s tmp])
      (2*x.length+1) := by
  induction x generalizing s y with
  | nil =>
    cases y with
    | cons => simp at len
    | nil =>
      refine (Runs.exit (c := allCode (work 26) tmp) (p := drop (work 25))
        (t := s) ?_).congr ?_ rfl
      · simp [allCode,execute,hx]
        <;> rw [← hx,Function.update_eq_self]
      · change s (work 25) = tail at hy
        simp only [List.reverse_nil,List.nil_append]
        rw [← hx,Function.update_eq_self,← hy,Function.update_eq_self,Function.update_eq_self]
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons a y =>
      let u := s[work 26 ↦ x][tmp ↦ b :: s tmp]
      have test : execute (allCode (work 26) tmp) s = (some true,u) := by
        simp only [allCode,execute,hx,List.head?_cons,List.tail_cons]
        congr 1
        store_eq
      have step := drop_runs (work 25) u
      have he : u (work 25) = (a :: y) ++ tail := hy
      rw [he,List.cons_append,List.tail_cons] at step
      have rest := ih y (Nat.succ.inj len) (s := u[work 25 ↦ y ++ tail]) rfl rfl
      refine (Runs.again test step rest).congr ?_ (by simp only [List.length_cons]; omega)
      funext q
      by_cases hq : q = work 25
      · subst q; simp [u]
      by_cases ht : q = work 26
      · subst q; simp [u]
      simp [u,Function.update_apply,hq,ht,List.append_assoc]

theorem replaceBank_runs (x y tail : List Bool) (len : x.length = y.length)
    {s : Store Reg} (hx : s (work 26) = x) (hy : s (work 25) = y ++ tail)
    (ht : s tmp = []) :
    Runs replaceBank s (s[work 26 ↦ []][work 25 ↦ x ++ tail]) (3*x.length+2) := by
  have peel := peelBank_runs x y tail len hx hy
  rw [ht,List.append_nil] at peel
  let u := s[work 26 ↦ List.nil][work 25 ↦ tail][tmp ↦ x.reverse]
  have mv := moveAll_eq (by decide : tmp ≠ work 25) x.reverse (s := u) rfl
  rw [List.reverse_reverse,List.length_reverse,show u (work 25) = tail from rfl] at mv
  refine (peel.seq mv).congr ?_ (by omega)
  funext q
  by_cases hq : q = work 25
  · subst q; simp [u]
  by_cases ht' : q = tmp
  · subst q; simp [u,ht]
  simp [u,Function.update_apply,hq,ht']

theorem cellWords_size (W : ℕ) (xs : List ℤ) :
    (cellWords W xs).length = xs.length * W := by
  induction xs with
  | nil => simp [cellWords]
  | cons x xs ih =>
    change (enc W x ++ cellWords W xs).length = _
    rw [List.length_append,enc_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end HasseCounting.Stack.SampleSweep
