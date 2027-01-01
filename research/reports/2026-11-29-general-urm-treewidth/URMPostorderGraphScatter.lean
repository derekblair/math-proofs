import URMPostorderGraphFirst

/-!
Write counted dictionaries from a reversed name stack and a parallel
stack of four-bit tags. Each target has a total count for the next
separator and separate boundary and interior counts. The parent bag
uses the same format, with an empty interior.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Scatter
open Links (Tape)
variable {p : Nat}

structure File where
  count : Nat
  border : Nat
  inside : Nat
  dict : Tape
  deriving DecidableEq

structure Bank where
  bag : File
  left : File
  right : File
  deriving DecidableEq

structure Mask where
  bag : Bool
  left : Bool
  right : Bool
  deriving DecidableEq

structure Tag where
  outer : Bool
  mask : Mask
  deriving DecidableEq

def empty : File := ⟨0,0,0,[]⟩
def blank : Bank := ⟨empty,empty,empty⟩

def File.cells (a : File) := a.count+a.border+a.inside+2*a.dict.length
def Bank.cells (b : Bank) := b.bag.cells+b.left.cells+b.right.cells

/-- At the head of a name push one count and no data. During the
write phase push one data cell and no count. -/
def put (enabled outer : Bool) (n : Nat) (t : Tape) (a : File) : File :=
  if enabled then
    ⟨a.count+n,if outer then a.border+n else a.border,
      if outer then a.inside else a.inside+n,t ++ a.dict⟩
  else a

def send (r : Tag) (n : Nat) (t : Tape) (b : Bank) : Bank :=
  ⟨put r.mask.bag r.outer n t b.bag,put r.mask.left r.outer n t b.left,
    put r.mask.right r.outer n t b.right⟩

inductive Mode where
  | pick | write (r : Tag) | rewind
  deriving DecidableEq

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  tags : List Tag
  data : Tape
  out : Bank
  deriving DecidableEq

def start (p : Nat) (rs : List Tag) (t : Tape) (b : Bank) : State :=
  ⟨.pick,p,0,rs,t,b⟩

def step (s : State) : Option State :=
  match s.pc with
  | .pick => match s.tags with
    | [] => none
    | r::rs => some {s with pc := .write r, tags := rs, out := send r 1 [] s.out}
  | .write r => match s.clock with
    | 0 => some {s with pc := .rewind}
    | c+1 => match s.data with
      | [] => none
      | x::xs => some {s with
          clock := c, spent := s.spent+1,
          data := xs, out := send r 0 [x] s.out}
  | .rewind => match s.spent with
    | 0 => some {s with pc := .pick}
    | n+1 => some {s with clock := s.clock+1, spent := n}

/-- Six bits reserve up to three copies of a pair, or two unary
marks on each target. There are eighteen control states. -/
def credit (s : State) :=
  s.clock+s.spent+6*(s.tags.length+s.data.length)+s.out.cells+5

private theorem put_size (a : File) (e h : Bool) (n : Nat) (t : Tape) :
    (put e h n t a).cells ≤ a.cells+2*(n+t.length) := by
  cases e <;> cases h <;> simp [put,File.cells] <;> omega

private theorem send_size (r : Tag) (n : Nat) (t : Tape) (b : Bank) :
    (send r n t b).cells ≤ b.cells+6*(n+t.length) := by
  have a := put_size b.bag r.mask.bag r.outer n t
  have l := put_size b.left r.mask.left r.outer n t
  have h := put_size b.right r.mask.right r.outer n t
  simp only [send,Bank.cells]
  omega

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,c,n,rs,u,b⟩ := s
  cases pc with
  | pick =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases e
      have h := send_size r 1 [] b
      simp only [credit,List.length_cons,List.length_nil] at *
      omega
  | write r =>
    cases c with
    | zero => cases e; exact Nat.le_refl _
    | succ c =>
      cases u with
      | nil => contradiction
      | cons x xs =>
        cases e
        have h := send_size r 0 [x] b
        simp only [credit,List.length_cons,List.length_nil] at *
        omega
  | rewind =>
    cases n <;> cases e <;> simp only [credit] <;> omega

private theorem put_add (e h : Bool) (a : File) (n m : Nat) (u v : Tape) :
    put e h (n+m) (v ++ u) a = put e h m v (put e h n u a) := by
  cases e <;> cases h <;> simp [put,Nat.add_assoc]

private theorem send_add (r : Tag) (b : Bank) (n m : Nat) (u v : Tape) :
    send r (n+m) (v ++ u) b = send r m v (send r n u b) := by
  simp only [send,put_add]

private theorem write (r : Tag) (k : Nat) (rs : List Tag) (u t : Tape) (b : Bank) :
    Run step ⟨.write r,u.length,k,rs,u ++ t,b⟩ (u.length+1)
      ⟨.rewind,0,k+u.length,rs,t,send r 0 u.reverse b⟩ := by
  induction u generalizing b k with
  | nil =>
    have z (e h : Bool) (a : File) : put e h 0 [] a = a := by cases e <;> cases h <;> rfl
    simp only [List.reverse_nil,send,z]
    exact .one rfl
  | cons x u ih =>
    rw [List.reverse_cons,send_add r b 0 0 [x] u.reverse,List.length_cons,
      show k+(u.length+1) = k+1+u.length by omega]
    exact .next rfl (ih (k+1) (send r 0 [x] b))

private theorem rewind (c n : Nat) (rs : List Tag) (t : Tape) (b : Bank) :
    Run step ⟨.rewind,c,n,rs,t,b⟩ (n+1) (start (c+n) rs t b) := by
  induction n generalizing c with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show c+(n+1) = c+1+n by omega]
    exact .next rfl (ih (c+1))

theorem one (r : Tag) (rs : List Tag) (x : BitVec p) (t : Tape) (b : Bank) :
    Run step (start p (r::rs) ((Dict.entry x).reverse ++ t) b) (2*p+3)
      (start p rs t (send r 1 (Dict.entry x) b)) := by
  have w := write r 0 rs (Dict.entry x).reverse t (send r 1 [] b)
  have z := send_add r b 1 0 [] (Dict.entry x)
  simp only [List.length_reverse,Dict.length_entry,Nat.zero_add,List.reverse_reverse] at w
  rw [List.append_nil] at z
  rw [← z] at w
  rw [show 2*p+3 = (p+1+(p+1))+1 by omega]
  have h := rewind 0 p rs t (send r 1 (Dict.entry x) b)
  rw [Nat.zero_add] at h
  exact .next rfl (w.append h)


/-- Logical bulk prepend, used only to specify a completed block. -/
def add (h : Bool) (xs : List (BitVec p)) (a : File) :=
  put true h xs.length (Dict.file xs) a

def block (h : Bool) (xs : List (BitVec p)) (f : BitVec p → Mask) (b : Bank) : Bank :=
  ⟨add h (xs.filter fun x => (f x).bag) b.bag,
    add h (xs.filter fun x => (f x).left) b.left,
    add h (xs.filter fun x => (f x).right) b.right⟩

private theorem add_cons (h : Bool) (xs : List (BitVec p)) (x : BitVec p)
    (f : BitVec p → Bool) (a : File) :
    add h ((x::xs).filter f) a = put (f x) h 1 (Dict.entry x) (add h (xs.filter f) a) := by
  cases e : f x
  · simp [e,put]
  · simp only [List.filter_cons,e,ite_true,add,List.length_cons,Dict.file,List.flatMap_cons]
    exact put_add true h a _ _ _ _

private theorem block_cons (h : Bool) (xs : List (BitVec p)) (x : BitVec p)
    (f : BitVec p → Mask) (b : Bank) :
    block h (x::xs) f b = send ⟨h,f x⟩ 1 (Dict.entry x) (block h xs f b) := by
  simp only [block,send,add_cons]

theorem scan (h : Bool) (xs : List (BitVec p)) (f : BitVec p → Mask)
    (rs : List Tag) (t : Tape) (b : Bank) :
    Run step (start p ((xs.map fun x => Tag.mk h (f x)).reverse ++ rs)
      ((Dict.file xs).reverse ++ t) b) (xs.length*(2*p+3))
      (start p rs t (block h xs f b)) := by
  induction xs generalizing rs t with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    cases h <;> exact .nil _
  | cons x xs ih =>
    have e : Dict.file (x::xs) = Dict.entry x ++ Dict.file xs := List.flatMap_cons
    rw [e,List.reverse_append,List.append_assoc,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,block_cons,List.length_cons,Nat.succ_mul]
    exact (ih (⟨h,f x⟩::rs) ((Dict.entry x).reverse ++ t)).append
      (one ⟨h,f x⟩ rs x t _)

end URMBitRun.Graph.Scatter

#print axioms URMBitRun.Graph.Scatter.step
#print axioms URMBitRun.Graph.Scatter.credit
#print axioms URMBitRun.Graph.Scatter.conserve
#print axioms URMBitRun.Graph.Scatter.one
#print axioms URMBitRun.Graph.Scatter.scan
