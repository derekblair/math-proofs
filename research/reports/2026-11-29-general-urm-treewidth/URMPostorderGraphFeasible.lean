import URMPostorderGraphDegree
import URMPostorderGraphOrdinal

/-!
An unconditional instance of the packet evaluator. Keep just the
required edges, with one occupancy bit per slot. The reply tests
ordinary matching feasibility under the two masks. A negative reply
rules out a uniquely restricted solution; a positive reply in general
still needs the separate forest test.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Feasible
open URMSeparator Typed
open Script (Unary Code)
open Degree (State required forget merge edge)
variable {t p w : Nat}

abbrev Key (t : Nat) := BitVec (t+1)

def pack (f : Fin (t+1) → Nat) : Key t :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (f i = 1))).cast List.length_ofFn

def read (k : Key t) : State t := ⟨fun i => (k.getLsbD i.val).toNat,true,0⟩

private theorem bit (f : Fin (t+1) → Nat) (i : Fin (t+1)) :
    (pack f).getLsbD i.val = decide (f i = 1) := by
  rw [pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem recover {f : Fin (t+1) → Nat} (le : ∀ i, f i ≤ 1) :
    (read (pack f)).load = f := by
  funext i
  change ((pack f).getLsbD i.val).toNat = _
  rw [bit]
  have small := le i
  by_cases eq : f i = 1
  · simp [eq]
  simp [show f i = 0 by omega]

theorem empty_key (t : Nat) : pack (fun _ : Fin (t+1) => 0) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit (fun _ : Fin (t+1) => 0) ⟨i,hi⟩]
  exact (BitVec.getLsbD_zero (w := t+1) (i := i)).symm

def project (s : State t) : Rows (Key t) Unit :=
  if s.ok then [(pack s.load,())] else []

def next (u : Unary t) (s : State t) : State t :=
  match u with
  | .add _ => s
  | .drop i => forget i s
  | .edge i j req allow z => merge s (edge i j req req allow z)

def algebra (t : Nat) : Algebra (Key t) Unit t where
  best _ _ := ()
  mul _ _ := ()
  start := [(0,())]
  unary u k := project (next u (read k))
  join x y := project (merge (read x) (read y))

private theorem scale_project (s : State t) :
    scale (algebra t) () (project s) = project s := by
  unfold project
  split <;> rfl

private theorem collect_project (s : State t) :
    collect (algebra t) (project s) = project s := by
  unfold project
  split <;> rfl

private theorem rejected {s : State t} (no : s.ok = false) : project s = [] := by
  simp [project,no]

private theorem accepted {s : State t} (yes : s.ok = true) :
    project s = [(pack s.load,())] := by
  simp [project,yes]

private theorem one (u : Unary t) (s : State t)
    (small : s.ok = true → ∀ i, s.load i ≤ 1) :
    collect (algebra t) ((project s).flatMap (single (algebra t) u)) = project (next u s) := by
  cases a : s.ok with
  | false =>
    have h : (next u s).ok = false := by cases u <;> simp [next,forget,merge,a]
    rw [rejected a,rejected h] <;> rfl
  | true =>
    rw [accepted a,List.flatMap_singleton]
    change collect (algebra t) (scale (algebra t) () (project (next u (read (pack s.load))))) = _
    rw [scale_project,collect_project]
    have eq := recover (small a)
    have ok : (read (pack s.load)).ok = true := rfl
    cases u <;> simp only [project,next,forget,merge,eq,ok,a]

private theorem both (s q : State t)
    (hs : s.ok = true → ∀ i, s.load i ≤ 1) (hq : q.ok = true → ∀ i, q.load i ≤ 1) :
    collect (algebra t) ((project s).flatMap fun x =>
      (project q).flatMap (pair (algebra t) x)) = project (merge s q) := by
  cases a : s.ok with
  | false =>
    have h : (merge s q).ok = false := by simp [merge,a]
    rw [rejected a,rejected h] <;> rfl
  | true =>
    rw [accepted a,List.flatMap_singleton]
    cases c : q.ok with
    | false =>
      have h : (merge s q).ok = false := by simp [merge,c]
      rw [rejected c,rejected h] <;> rfl
    | true =>
      rw [accepted c,List.flatMap_singleton]
      change collect (algebra t) (scale (algebra t) () (scale (algebra t) ()
        (project (merge (read (pack s.load)) (read (pack q.load)))))) = _
      rw [scale_project,scale_project,collect_project]
      have ls := recover (hs a)
      have lq := recover (hq c)
      have os : (read (pack s.load)).ok = true := rfl
      have oq : (read (pack q.load)).ok = true := rfl
      simp only [project,merge,ls,lq,os,oq,a,c]

/-- Every actual collected table is either empty or a single row.
An empty required set gives a present row with a zero key. -/
theorem tables {d : Code p w t} {r : Slots.Map t} {b v : Slots.Region}
    {es : List (Row p w)} (ok : Slots.Legal names d r b v es) :
    solve (algebra t) d = project (Degree.run required d) := by
  induction ok with
  | leaf =>
    rw [solve,Degree.run]
    change [((0 : Key t),())] = [(pack (fun _ : Fin (t+1) => 0),())]
    rw [empty_key]
  | add _ _ _ h ih =>
    rw [solve,ih,Degree.run]
    exact one (.add _) _ (Degree.exact_run required h).bit
  | drop _ _ h ih =>
    rw [solve,ih,Degree.run]
    exact one (.drop _) _ (Degree.exact_run required h).bit
  | edge e _ _ h ih =>
    rw [solve,ih,Degree.run]
    exact one (.edge _ _ e.2.1 e.2.2.1 e.2.2.2.toInt) _ (Degree.exact_run required h).bit
  | join _ l q il iq =>
    rw [solve,il,iq,Degree.run]
    exact both _ _ (Degree.exact_run required l).bit (Degree.exact_run required q).bit
  | change _ _ ih => exact ih

private theorem room (b : Nat) : b ≤ Width.key b := by
  unfold Width.key
  rw [Nat.add_mul]
  omega

private theorem narrow (x : Key t) :
    (x.setWidth (Width.key (t+1))).setWidth (t+1) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (room _),BitVec.setWidth_eq]

def codec (t R : Nat) : Codec (Key t) Unit (Width.key (t+1)) where
  key x := x.setWidth (Width.key (t+1))
  bits _ := List.replicate R false
  inj x y eq := by
    have a := congrArg (BitVec.setWidth (t+1)) eq
    rwa [narrow,narrow] at a

def format (t R : Nat) : Ordinal.Format (codec t R) R where
  key x := some (x.setWidth (t+1))
  payload _ := some ()
  key_read x := congrArg some (narrow x)
  payload_read _ := rfl
  size _ := List.length_replicate

private theorem size (s : State t) (h : Nat) : (project s).length ≤ 2^h := by
  have pos : 1 ≤ 2^h := Nat.pow_pos (by decide)
  unfold project
  split
  · exact pos
  · exact Nat.zero_le _

theorem fits (t h : Nat) : Ordinal.Fits (algebra t) h where
  leaf := Nat.pow_pos (by decide)
  unary _ _ := size _ _
  join _ _ := size _ _

def accepts (es : List (Row p w)) := (Degree.run required (tree es)).ok

theorem answer (es : List (Row p w)) (R : Nat) :
    Readout.reply R ((probe 0 (solve (algebra (width es)) (tree es))).map
      (codec (width es) R).bits) = accepts es :: List.replicate R false := by
  have a : solve (algebra (width es)) (tree es) = project (Degree.run required (tree es)) :=
    tables (Slots.number_ok names (Build.group names es).2.2)
  have load := funext (Degree.root required es).2.2
  rw [a,project,load,empty_key,accepts]
  cases (Degree.run required (tree es)).ok <;> simp [probe,Readout.reply,Readout.payload,codec,width]

/-- No assumptions on simplicity, masks, row rules, codecs or alternatives.
The payload is all zeros even on success. Only the leading bit matters. -/
theorem packet (es : List (Row p w)) (suffix : Trial.Word) :
    let t := width es
    let R := PacketReply.field es
    PacketReply.Returns es suffix (Ordinal.best (format t R) (algebra t))
      (Ordinal.branch (format t R) (algebra t)) (accepts es :: List.replicate R false) ∧
    (accepts es = true ↔ ∃ pick, Degree.Matching pick es) := by
  refine ⟨?_,Degree.feasible es⟩
  have h := Ordinal.run es suffix (0 : Key (width es))
    (format (width es) (PacketReply.field es)) (algebra (width es)) (fits _ _)
    (BitVec.setWidth_zero _ _)
  rw [answer] at h
  exact h

end URMBitRun.Graph.Feasible

#print axioms URMBitRun.Graph.Feasible.recover
#print axioms URMBitRun.Graph.Feasible.empty_key
#print axioms URMBitRun.Graph.Feasible.tables
#print axioms URMBitRun.Graph.Feasible.fits
#print axioms URMBitRun.Graph.Feasible.answer
#print axioms URMBitRun.Graph.Feasible.packet
