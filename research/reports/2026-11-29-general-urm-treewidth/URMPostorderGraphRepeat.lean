import URMPostorderGraphGuess

/-!
Repeat until the entire bag tree succeeds. The root file supplies
the induction bound, but the transitions never inspect a fuel value.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Guess
open URMSeparator
open Frame (item)
open Reply (ids)
open Descent (context peak)
variable {p w : Nat} {U : List (BitVec p)}

theorem below {i n : Nat} (f : Nat → Nat) (le : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => rw [show i = 0 by omega,peak]; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases h : i = n+1
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem more {a b : Nat} (le : a ≤ b) (s : State) (h : Fits a s) : Fits b s := by
  cases s <;> simp only [Fits] at h ⊢
  case run =>
    obtain ⟨n,l,r⟩ := h
    exact ⟨n,Nat.le_trans l le,r⟩
  all_goals exact Nat.le_trans h le

def Solved (es : List (Row p w)) (U : List (BitVec p)) (k : Nat) (ans : Nat × Bags) :=
  let b := peak (space p es.length U.length) ans.1
  let a := peak (time p es.length U.length) ans.1
  k ≤ ans.1 ∧ ∃ n o, n ≤ (ans.1+1-k)*a ∧
    Segment step (Fits b) (start (context es k) (item U)) n
      (.done (context es ans.1) (item U) o) ∧
    Fits b (.done (context es ans.1) (item U) o) ∧ Traversal.Written p ans.2 [] o

private theorem hit (es : List (Row p w)) (nd : (ids U).Nodup) (k : Nat) (t : Bags)
    (h : (Build.grow (Build.graph names es) k U.length [] (ids U)).2 = some t) :
    Solved es U k (k,t) := by
  obtain ⟨n,s,l,r,ok⟩ := attempt es U nd k
  rw [h] at ok
  obtain ⟨o,rfl,w,f⟩ := ok
  have b := below (space p es.length U.length) (Nat.le_refl k)
  refine ⟨Nat.le_refl _,n,o,?_,r.embed id (more b) (fun _ _ e => e),more b _ f,w⟩
  simp only [show k+1-k = 1 by omega,Nat.one_mul]
  exact Nat.le_trans l (below _ (Nat.le_refl _))

private theorem miss (es : List (Row p w)) (nd : (ids U).Nodup) (k : Nat) (z : Nat × Bags)
    (h : (Build.grow (Build.graph names es) k U.length [] (ids U)).2 = none)
    (ih : Solved es U (k+1) z) : Solved es U k z := by
  obtain ⟨n,s,l,r,ok⟩ := attempt es U nd k
  rw [h] at ok
  change s = start (context es (k+1)) (item U) at ok
  subst s
  obtain ⟨le,m,o,mc,u,v,w⟩ := ih
  have lower : k ≤ z.1 := by omega
  have b := below (space p es.length U.length) lower
  refine ⟨lower,_,o,?_,(r.embed id (more b) (fun _ _ e => e)).append u,v,w⟩
  rw [show z.1+1-k = z.1+1-(k+1)+1 by omega,Nat.succ_mul,Nat.add_comm n]
  exact Nat.add_le_add mc (Nat.le_trans l (below _ lower))

theorem scan (es : List (Row p w)) (nd : (ids U).Nodup) (n k : Nat)
    (last : U.length < k+n) :
    Solved es U k (Build.scan (Build.graph names es) (ids U) n k).2 := by
  induction n generalizing k with
  | zero =>
    have h : (ids U).length ≤ 3*k+1 := by rw [ids,List.length_map]; omega
    apply hit es nd k (.bag (ids U) 0 .empty .empty)
    generalize U.length = fuel
    cases fuel <;> simp only [Build.grow,List.nil_append,ite_eq_left h,Build.leaf]
  | succ n ih =>
    rw [Build.scan]
    dsimp only
    rw [show (ids U).length = U.length from List.length_map _]
    cases e : (Build.grow (Build.graph names es) k U.length [] (ids U)).2 with
    | some t => exact hit es nd k t e
    | none => exact miss es nd k _ e (ih (k+1) (by omega))

def total (p m d j : Nat) := j*peak (time p m d) j
def storage (p m d j : Nat) := peak (space p m d) j

theorem search (es : List (Row p w)) (nd : (ids U).Nodup) :
    let a := Build.search (Build.graph names es) (ids U)
    let b := storage p es.length U.length a.2.1
    ∃ n o, n ≤ total p es.length U.length a.2.1 ∧
      Segment step (Fits b) (start (context es 1) (item U)) n
        (.done (context es a.2.1) (item U) o) ∧
      Fits b (.done (context es a.2.1) (item U) o) ∧ Traversal.Written p a.2.2 [] o := by
  have h := (scan es nd (ids U).length 1 (by rw [ids,List.length_map]; omega)).2
  simp only [Nat.add_sub_cancel] at h
  exact h

end URMBitRun.Graph.Guess

#print axioms URMBitRun.Graph.Guess.scan
#print axioms URMBitRun.Graph.Guess.search
