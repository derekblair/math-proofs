import URMPostorderGraphCensus

/-!
Unframe exactly one counted dictionary at a time. Probe it, write
its header above the answers and erase it. Reverse preorder on input
gives preorder on output. The five other parked fields and the suffix
stay outside this controller.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Coverage
open URMSeparator
open Frame (Item Stack)
open Mask (Tape)
variable {p w : Nat}

structure Bank where
  m : Nat
  clock : Nat
  x : Trial.Word
  y : Trial.Word
  deriving DecidableEq

def bank (es : List (Row p w)) : Bank := ⟨es.length,p,(columns es).x,(columns es).y⟩

inductive State where
  | read (c : Bank) (s : Frame.State) (o : Tape)
  | scan (b : Bool) (t : Stack) (s : Mask.State)
  | erase (c : Bank) (x : Item) (t : Stack) (o : Tape)

def start (c : Bank) (t : Stack) (o : Tape) := State.read c (Frame.empty,t) o

def step : State → Option State
  | .read c s o => match Frame.pop s with
    | some y => some (.read c y o)
    | none => match s.2 with
      | .stop b::t => some (.scan b t (Mask.start c.m c.clock c.x c.y s.1 o))
      | _ => none
  | .scan b t s => match s.pc with
    | .done => some (.erase ⟨s.m,s.clock,s.x,s.y⟩ ⟨s.r.todo,s.r.input⟩ t (.head b::s.out))
    | _ => (Mask.step s).map (.scan b t)
  | .erase c ⟨n+1,d⟩ t o => some (.erase c ⟨n,d⟩ t o)
  | .erase c ⟨0,_::d⟩ t o => some (.erase c ⟨0,d⟩ t o)
  | .erase c ⟨0,[]⟩ t o => some (start c t o)

def Bank.cells (c : Bank) := c.m+4*c.clock+c.x.length+c.y.length

def cells : State → Nat
  | .read c (x,t) o | .erase c x t o =>
    c.cells+x.n+2*x.data.length+2*t.length+o.length+10
  | .scan _ t s => Mask.cells s+2*t.length+1

theorem growth (u v : State) (e : step u = some v) : cells v ≤ cells u+1 := by
  cases u with
  | read c s o =>
    obtain ⟨⟨n,d⟩,t⟩ := s
    cases t with
    | nil => contradiction
    | cons a t =>
      cases a <;> cases e <;>
        simp only [cells,Mask.start,Mask.cells,Bank.cells,Probe.start,Probe.cells,
          List.length_nil,List.length_cons] <;> omega
  | scan b t s =>
    simp only [step] at e
    split at e
    · cases e
      simp only [cells,Bank.cells,Mask.cells,Probe.cells,List.length_cons]; omega
    · obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp e
      have := Mask.growth _ _ h
      simp only [cells]; omega
  | erase c x t o =>
    obtain ⟨n,d⟩ := x
    cases n <;> cases d <;> cases e <;>
      simp only [start,Frame.empty,cells,List.length_nil,List.length_cons] <;> omega

private theorem erase (c : Bank) (x : Item) (t : Stack) (o : Tape) :
    Run step (.erase c x t o) (x.size+1) (start c t o) := by
  obtain ⟨n,d⟩ := x
  simp only [Frame.Item.size]
  induction n with
  | succ n ih => rw [Nat.succ_add]; exact .next rfl ih
  | zero =>
    rw [Nat.zero_add]
    induction d with
    | nil => exact .one rfl
    | cons a d ih => exact .next rfl ih

private theorem unframe (c : Bank) (b : Bool) (x : Item) (t : Stack) (o : Tape) :
    Run step (start c (Frame.save b x t) o) (x.size+1)
      (.scan b t (Mask.start c.m c.clock c.x c.y x o)) := by
  have lift {s v : Frame.State} {n : Nat} (h : Run Frame.pop s n v) :
      Run step (.read c s o) n (.read c v o) := by
    induction h with
    | nil => exact .nil _
    | next e _ ih => exact .next (by simp only [step,e]) ih
  obtain ⟨n,d⟩ := x
  exact (lift (Frame.pass b ⟨n,d⟩ t).2.run).append (.one rfl)

def frame (b : Bool) (s : List Nat) (es : List (Row p w)) (o : Tape) : Tape :=
  .head b :: (Mask.line es s ++ o)

theorem one (es : List (Row p w)) (b : Bool) (d : List (BitVec p)) (t : Stack) (o : Tape) :
    let x := Frame.item d
    Run step (start (bank es) (Frame.save b x t) o)
      (x.size+1+(Mask.time es.length d.length p+(x.size+1)+1))
      (start (bank es) t (frame b (Reply.ids d) es o)) := by
  intro x
  have lift {s v : Mask.State} {n : Nat} (h : Run Mask.step s n v) :
      Run step (.scan b t s) n (.scan b t v) := by
    induction h with
    | nil => exact .nil _
    | @next s u v n e _ ih =>
      refine .next ?_ ih
      cases a : s.pc
      case done => simp [Mask.step,a] at e
      all_goals simp only [step,a,e,Option.map_some]
  rw [show Mask.time es.length d.length p+(x.size+1)+1 =
    Mask.time es.length d.length p+(x.size+1+1) by omega]
  exact (unframe _ _ _ _ _).append ((lift (Mask.pass es d o)).append
    (.next rfl (erase (bank es) x t _)))

def fork : Bags → Bool
  | .empty => false
  | .bag .. => true

def file (es : List (Row p w)) : Bags → Tape → Tape
  | .empty,o => o
  | .bag s _ l r,o => frame (fork l) s es (file es l (file es r o))

theorem nonempty {d : Bags} {s t : Stack} (h : Traversal.Written p d s t) :
    fork d = true ∧ s.length < t.length := by
  induction h with
  | leaf => exact ⟨rfl,by rw [Frame.length]; omega⟩
  | fork _ _ _ _ a b =>
    have := a.2
    rw [Frame.length] at this
    exact ⟨rfl,by omega⟩

def rate (m p L : Nat) := Mask.time m L p+3

private theorem charge (m p L : Nat) (x : Item) (h : x.n ≤ L) :
    x.size+1+(Mask.time m x.n p+(x.size+1)+1) ≤ (x.size+1)*rate m p L := by
  have a := Mask.monotone m p h
  have b := Nat.mul_le_mul_left x.size (show 2 ≤ rate m p L by unfold rate; omega)
  rw [Nat.succ_mul]
  unfold rate at *
  omega

theorem pass (es : List (Row p w)) {d : Bags} {s t : Stack} (h : Traversal.Written p d s t)
    (o : Tape) (L : Nat) (le : t.length ≤ L) :
    ∃ n, n+s.length*rate es.length p L ≤ t.length*rate es.length p L ∧
      Run step (start (bank es) t o) n (start (bank es) s (file es d o)) := by
  induction h generalizing o with
  | leaf u s =>
    rw [Frame.length] at le ⊢
    have z := charge es.length p L (Frame.item u) (by unfold Frame.Item.size at le; omega)
    rw [Nat.add_assoc s.length,Nat.add_mul]
    exact ⟨_,by rw [Nat.add_comm]; exact Nat.add_le_add_left z _,one es false u s o⟩
  | @fork u j l r s a t left right il ir =>
    have la := (nonempty left).2
    have lt := (nonempty right).2
    obtain ⟨i,bi,ri⟩ := ir o le
    obtain ⟨k,bk,rk⟩ := il (file es r o) (by omega)
    rw [Frame.length] at la bk
    have z := charge es.length p L (Frame.item u) (by unfold Frame.Item.size at la; omega)
    rw [Nat.add_assoc s.length,Nat.add_mul] at bk
    rw [file,(nonempty left).1]
    refine ⟨_,?_,(ri.append rk).append (one es true u s _)⟩
    change _ + ((Frame.item u).size+1+(Mask.time es.length (Frame.item u).n p+
      ((Frame.item u).size+1)+1)) + _ ≤ _
    omega

end URMBitRun.Graph.Coverage

#print axioms URMBitRun.Graph.Coverage.step
#print axioms URMBitRun.Graph.Coverage.growth
#print axioms URMBitRun.Graph.Coverage.one
#print axioms URMBitRun.Graph.Coverage.nonempty
#print axioms URMBitRun.Graph.Coverage.pass
