import URMPostorderGraphLinks

/-!
Bit ports for residual search. Move one word under a unary clock, or
move a whole tape. The return pass allows fanout or erasure. A second
port compares singleton registers and restores both. The continuations
at each call site just route the returned tapes and comparison bit.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Port
open Links (Tape)
variable {α : Type}

inductive Write where
  | erase | once | twice
  deriving DecidableEq

def send (w : Write) (x a b : Tape) : Tape × Tape :=
  match w with
  | .erase => (a,b)
  | .once => (x ++ a,b)
  | .twice => (x ++ a,x ++ b)

inductive Op (α : Type) where
  | stop
  | jump (t : α)
  | move (all : Bool) (w : Write) (i a b : Tape) (k : Tape → Tape → Tape → α)
  | test (x y : Tape) (k : Bool → Tape → Tape → α)

inductive State (α : Type) where
  | ready (clock : Nat) (s : α)
  | read (clock used : Nat) (all : Bool) (w : Write) (i v a b : Tape)
      (k : Tape → Tape → Tape → α)
  | write (clock used : Nat) (all : Bool) (w : Write) (i v a b : Tape)
      (k : Tape → Tape → Tape → α)
  | check (clock : Nat) (eq : Bool) (x y u v : Tape) (k : Bool → Tape → Tape → α)
  | restore (clock : Nat) (eq : Bool) (x y u v : Tape) (k : Bool → Tape → Tape → α)

open State
variable (δ : α → Op α)

def step : State α → Option (State α)
  | .ready c s =>
    match δ s with
    | .stop => none
    | .jump t => some (.ready c t)
    | .move all w i a b k => some (.read c 0 all w i [] a b k)
    | .test x y k => some (.check c true x y [] [] k)
  | .read c d true w [] v a b k => some (.write c d true w [] v a b k)
  | .read c d true w (z::zs) v a b k => some (.read c d true w zs (z::v) a b k)
  | .read 0 d false w i v a b k => some (.write 0 d false w i v a b k)
  | .read (_+1) _ false _ [] _ _ _ _ => none
  | .read (c+1) d false w (z::zs) v a b k => some (.read c (d+1) false w zs (z::v) a b k)
  | .write c _ _ _ i [] a b k => some (.ready c (k i a b))
  | .write c d all w i (z::zs) a b k =>
    let o := send w [z] a b
    some (.write (if all then c else c+1) (if all then d else d-1) all w i zs o.1 o.2 k)
  | .check c e [] [] u v k => some (.restore c e [] [] u v k)
  | .check c e (z::xs) (w::ys) u v k =>
    some (.check c (e && z == w) xs ys (z::u) (w::v) k)
  | .restore c e x y [] [] k => some (.ready c (k e x y))
  | .restore c e x y (z::u) (w::v) k => some (.restore c e (z::x) (w::y) u v k)
  | _ => none

def Within (c : Nat) (s : α) (n : Nat) (t : α) : Prop :=
  ∃ m ≤ n, Run (step δ) (ready c s) m (ready c t)

variable {δ} {s t u : α} {c m n : Nat}

theorem Within.weaken (a : Within δ c s m t) (h : m ≤ n) : Within δ c s n t := by
  obtain ⟨j,b,r⟩ := a
  exact ⟨j,Nat.le_trans b h,r⟩

theorem Within.thenDo (a : Within δ c s m t) (b : Within δ c t n u) :
    Within δ c s (m+n) u := by
  obtain ⟨i,hi,x⟩ := a
  obtain ⟨j,hj,y⟩ := b
  exact ⟨i+j,Nat.add_le_add hi hj,x.append y⟩

theorem jump (h : δ s = .jump t) : Within δ c s 1 t :=
  ⟨1,Nat.le_refl _,.one (by rw [step,h])⟩

private theorem readBlock (x i v a b : Tape) (d : Nat) (w : Write) (k : Tape → Tape → Tape → α) :
    Run (step δ) (read x.length d false w (x ++ i) v a b k) (x.length+1)
      (write 0 (d+x.length) false w i (x.reverse ++ v) a b k) := by
  induction x generalizing v d with
  | nil => exact .one rfl
  | cons z x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show d+(x.length+1) = d+1+x.length by omega]
    exact .next rfl (ih (z::v) (d+1))

private theorem readAll (x v a b : Tape) (w : Write) (k : Tape → Tape → Tape → α) :
    Run (step δ) (read c 0 true w x v a b k) (x.length+1)
      (write c 0 true w [] (x.reverse ++ v) a b k) := by
  induction x generalizing v with
  | nil => exact .one rfl
  | cons z x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih (z::v))

private theorem deliver (v i a b : Tape) (all : Bool) (w : Write) (k : Tape → Tape → Tape → α) :
    let o := send w v.reverse a b
    Run (step δ) (write c (if all then 0 else v.length) all w i v a b k) (v.length+1)
      (ready (if all then c else c+v.length) (k i o.1 o.2)) := by
  induction v generalizing c a b with
  | nil => cases all <;> cases w <;> exact .one rfl
  | cons z v ih =>
    let o := send w [z] a b
    have eq : send w (z::v).reverse a b = send w v.reverse o.1 o.2 := by
      cases w <;> simp [o,send,List.reverse_cons]
    rw [eq]
    cases all
    · rw [List.length_cons,show c+(v.length+1) = c+1+v.length by omega]
      exact .next rfl (ih (c := c+1) o.1 o.2)
    · exact .next rfl (ih (c := c) o.1 o.2)

def cost (c : Nat) := 2*c+3

theorem block {x i a b : Tape} {w : Write} {k : Tape → Tape → Tape → α}
    (h : δ s = .move false w (x ++ i) a b k) (len : x.length = c) :
    Within δ c s (cost c) (k i (send w x a b).1 (send w x a b).2) := by
  subst c
  have r := readBlock (δ := δ) x i [] a b 0 w k
  have d := deliver (δ := δ) (c := 0) x.reverse i a b false w k
  simp only [Nat.zero_add,List.append_nil,List.length_reverse,List.reverse_reverse,
    Bool.false_eq_true,ite_false] at r d
  refine ⟨_,?_,Run.next (by rw [step,h]) (r.append d)⟩
  unfold cost; omega

theorem whole {x a b : Tape} {w : Write} {k : Tape → Tape → Tape → α}
    (h : δ s = .move true w x a b k) :
    Within δ c s (cost x.length) (k [] (send w x a b).1 (send w x a b).2) := by
  have r := readAll (δ := δ) (c := c) x [] a b w k
  have d := deliver (δ := δ) (c := c) x.reverse [] a b true w k
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,ite_true] at r d
  refine ⟨_,?_,Run.next (by rw [step,h]) (r.append d)⟩
  unfold cost; omega

private theorem compareWords (x y u v : Tape) (e : Bool) (k : Bool → Tape → Tape → α)
    (len : x.length = y.length) :
    Run (step δ) (check c e x y u v k) (x.length+1)
      (restore c (e && decide (x = y)) [] [] (x.reverse ++ u) (y.reverse ++ v) k) := by
  induction x generalizing y u v e with
  | nil => cases y with
    | nil => simp only [decide_true,Bool.and_true]; exact .one rfl
    | cons => simp at len
  | cons z x ih =>
    cases y with
    | nil => simp at len
    | cons w y =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append]
      have eq : decide (z::x = w::y) = ((z == w) && decide (x=y)) := by
        apply Bool.eq_iff_iff.mpr; simp
      rw [eq,← Bool.and_assoc]
      exact .next rfl (ih y (z::u) (w::v) _ (by simpa using len))

private theorem restoreWords (u v x y : Tape) (e : Bool) (k : Bool → Tape → Tape → α)
    (len : u.length = v.length) :
    Run (step δ) (restore c e x y u v k) (u.length+1)
      (ready c (k e (u.reverse ++ x) (v.reverse ++ y))) := by
  induction u generalizing v x y with
  | nil => cases v with
    | nil => exact .one rfl
    | cons => simp at len
  | cons z u ih =>
    cases v with
    | nil => simp at len
    | cons w v =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append]
      exact .next rfl (ih v (z::x) (w::y) (by simpa using len))

theorem test {x y : Tape} {k : Bool → Tape → Tape → α}
    (h : δ s = .test x y k) (len : x.length = y.length) :
    Within δ c s (cost x.length) (k (decide (x = y)) x y) := by
  have r := compareWords (δ := δ) (c := c) x y [] [] true k len
  have d := restoreWords (δ := δ) (c := c) x.reverse y.reverse [] [] (decide (x = y)) k
    (by simpa using len)
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,Bool.true_and] at r d
  refine ⟨_,?_,Run.next (by rw [step,h]) (r.append d)⟩
  unfold cost; omega

end URMBitRun.Graph.Port

#print axioms URMBitRun.Graph.Port.step
#print axioms URMBitRun.Graph.Port.Within.thenDo
#print axioms URMBitRun.Graph.Port.jump
#print axioms URMBitRun.Graph.Port.block
#print axioms URMBitRun.Graph.Port.whole
#print axioms URMBitRun.Graph.Port.test
