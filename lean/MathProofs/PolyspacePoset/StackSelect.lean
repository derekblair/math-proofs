import MathProofs.PolyspacePoset.StackTerminal
import MathProofs.PolyspacePoset.StackInspect

/-! Decide the structural cases directly on the request
encoding. Even a declined request returns to the same start
configuration before transferring to the remaining program. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {n : ℕ} {s : Machine.Matrix n}

def onCore (p : Prog) :=
  let v := Prog.seq tagPair (bit .left false)
  let k := Prog.seq v (unary .left false)
  inspectAfter v (inspectAfter k (inspectAfter (.seq k (bit .left false)) p coreOne) p) p

def onTerminal (p : Prog) :=
  inspectAfter (.seq tagPair (half .left)) terminalMore (inspectAfter tagPair p leftEnd)

def onScan (p : Prog) := inspectAfter (scanHeader .left) scanMore p
def dispatch (p : Prog) := splitTag (onCore p) (onTerminal p) (onScan p) p

def covered : Request s → Bool
  | .core _ (_+1) [_] _ _ => true
  | .terminal (.left ..) _ _ => true
  | .terminal (.right ..) (_::_) _ => true
  | .scan _ (_::_) _ _ => true
  | _ => false

def Completes (p : Prog) (r : Request s) (t : ℕ) :=
  Runs p (start n (putTask r)) (blank n [] (raw (expand r))) t

def allowance (r : Request s) (t : ℕ) := 3*fee (putTask r)+localCost (putTask r)+t

theorem core_select {p : Prog} {t : ℕ} (v : Bool) (k : ℕ) (q o : DomainList s) (a : ℕ)
    (rest : covered (.core v k q o a) = false → Completes p (.core v k q o a) t) :
    Completes (onCore p) (.core v k q o a) (allowance (.core v k q o a) t) := by
  let u := putDomain o ++ putNat a
  let w := putDomain q ++ u
  have cv := (two_bits false false).cat (copies_flag .left v)
  have ck := cv.cat (copies_nat .left k)
  have view : putTask (.core v k q o a) = false::false::v::(putNat k ++ w) := by
    simp [putTask,w,u]
  unfold Completes allowance onCore
  cases k with
  | zero =>
    apply Runs.more (inspect_run cv false (v := w) view (rest rfl))
    omega
  | succ k =>
    rw [put_succ,List.cons_append] at view
    have e : putTask (.core v (k+1) q o a) = ([false,false]++[v]++putNat (k+1))++w := by
      rw [view,put_succ]
      rfl
    cases q with
    | nil =>
      apply Runs.more (inspect_run cv true (v := putNat k ++ w) view
        (inspect_run ck false (v := u) e (rest rfl)))
      omega
    | cons x xs =>
      have a1 : putTask (.core v (k+1) (x::xs) o a) =
          ([false,false]++[v]++putNat (k+1))++true::(putNat xs.length++(labelFields (x::xs)++u)) := by
        simpa only [w,putDomain,List.length_cons,put_succ,List.append_assoc,List.cons_append] using e
      have a2 := ck.cat (copies_flag .left true)
      cases xs with
      | nil =>
        have a3 := a1
        rw [show putNat ([] : DomainList s).length = [false] from rfl,List.singleton_append] at a3
        apply Runs.more (inspect_run cv true (v := putNat k ++ w) view
          (inspect_run ck true a1
            (inspect_run a2 false (v := labelFields [x] ++ u)
              (by simp only [a3,List.append_assoc,List.cons_append,List.nil_append]) (core_one v k x o a))))
        omega
      | cons y ys =>
        have a3 := a1
        rw [List.length_cons,put_succ ys.length,List.cons_append] at a3
        apply Runs.more (inspect_run cv true (v := putNat k ++ w) view
          (inspect_run ck true a1
            (inspect_run a2 true (v := putNat ys.length ++ (labelFields (x::y::ys) ++ u))
              (by simp only [a3,List.append_assoc,List.cons_append,List.nil_append]) (rest rfl))))
        omega

end PolyspacePoset.Store.Physical.Builder
