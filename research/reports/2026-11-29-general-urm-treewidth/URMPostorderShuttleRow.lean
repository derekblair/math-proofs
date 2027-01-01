import URMPostorderShuttle
import URMPostorderPins

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

def rewriteBits (m : Mode) (hit : Bool) (a b : List Bool) : List Bool :=
  if hit then match m with
    | .erase => List.replicate a.length false
    | .fill => b
    | .look => a
  else a

theorem rewrite_cons (m : Mode) (h a b : Bool) (xs ys : List Bool) :
    rewriteBits m h (a::xs) (b::ys) =
      changeBit m h a b :: rewriteBits m h xs ys := by
  cases m <;> cases h <;> simp [rewriteBits,changeBit,List.replicate_succ]

theorem cross_succ (p : ℕ) : cross (p+1) = .compare :: (cross p ++ [.restore]) := by
  simp only [cross,List.replicate_succ,List.cons_append,List.append_assoc]
  rw [← List.replicate_succ',List.replicate_succ]

theorem cross_run (m : Mode) (a b : List Bool) (len : b.length = a.length) (s : State) :
    let h := pick m s.used (s.equal && decide (a = b)) s.taken
    run m (cross a.length) {s with file := a ++ s.file, key := b ++ s.key} =
      some {s with
        file := rewriteBits m h a b ++ s.file, key := b ++ s.key,
        equal := s.equal && decide (a = b), hit := h,
        taken := s.taken || h, hits := h :: s.hits} := by
  induction a generalizing b s with
  | nil =>
    have : b = [] := List.eq_nil_of_length_eq_zero len
    subst b
    cases m <;> simp [cross,run,step,rewriteBits]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have eq : (s.equal && (x == y) && decide (xs = ys)) =
          (s.equal && decide (x::xs = y::ys)) := by
        cases x <;> cases y <;> simp
      specialize ih ys (Nat.succ.inj len) {s with
        saved := (x,y)::s.saved,
        equal := s.equal && (x == y)}
      simp only [List.length_cons,cross_succ,List.cons_append,run,step,Option.bind_some,
        append_run,ih,eq,rewrite_cons]


theorem advance_run (m : Mode) (a : List Bool) (s : State) :
    run m (List.replicate a.length .advance) {s with file := a ++ s.file} =
      some {s with back := a.reverse ++ s.back} := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,run,step,
      Option.bind_some,List.reverse_cons,List.append_assoc,List.nil_append] using
      ih {s with back := x::s.back}

theorem rewind_run (m : Mode) (a : List Bool) (s : State) :
    run m (List.replicate a.length .rewind) {s with back := a ++ s.back} =
      some {s with file := a.reverse ++ s.file} := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,run,step,
      Option.bind_some,List.reverse_cons,List.append_assoc,List.nil_append] using
      ih {s with file := x::s.file}

theorem turn_run (m : Mode) (a : List Bool) (s : State) :
    run m (List.replicate a.length .turn) {s with hits := a ++ s.hits} =
      some {s with pins := a.reverse ++ s.pins} := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,run,step,
      Option.bind_some,List.reverse_cons,List.append_assoc,List.nil_append] using
      ih {s with pins := x::s.pins}

variable {p b : ℕ}
abbrev Entry (p : ℕ) := Bool × BitVec p

def word (x : BitVec p) := List.ofFn fun i : Fin p => x.getLsbD i.val

theorem word_len (x : BitVec p) : (word x).length = p := List.length_ofFn

theorem word_inj : Function.Injective (@word p) := by
  intro x y eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun a : List Bool => a[i]?) eq
  simpa [word,hi] using this

theorem word_zero (p : ℕ) : word (0 : BitVec p) = List.replicate p false := by
  apply List.ext_getElem
  · simp [word]
  · intro i h k
    simp [word]

def field (a : Entry p) := a.1 :: word a.2

def update (m : Mode) (hit : Bool) (a : Entry p) (x : BitVec p) : Entry p :=
  if hit then match m with
    | .erase => (false,0)
    | .fill => (true,x)
    | .look => a
  else a

theorem field_update (m : Mode) (h : Bool) (a : Entry p) (x : BitVec p) :
    field (update m h a x) =
      changeBit m h a.1 true :: rewriteBits m h (word a.2) (word x) := by
  cases h <;> cases m <;> simp [field,update,rewriteBits,changeBit,word_len]
  exact word_zero p


def matchPin (m : Mode) (a : Entry p) (x : BitVec p) (taken : Bool) :=
  pick m a.1 (decide (a.2 = x)) taken

abbrev Reg := Bool × Bool × Bool

def port (f k r h : List Bool) (t : Bool) (z : Reg) : State :=
  {file := f, key := k, back := r, hits := h, taken := t, used := z.1,
   equal := z.2.1, hit := z.2.2}

theorem row_run (m : Mode) (a : Entry p) (x : BitVec p) (f r h : List Bool)
    (t : Bool) (z : Reg) :
    let g := matchPin m a x t
    ∃ u, run m (row p) (port (field a ++ f) (word x) r h t z) =
      some (port f (word x) ((field (update m g a x)).reverse ++ r) (g::h) (t || g) u) := by
  let e := decide (a.2 = x)
  let g := matchPin m a x t
  let s := port f [] r h t (a.1,true,z.2.2)
  have h₁ := cross_run m (word a.2) (word x) (by rw [word_len,word_len]) s
  simp only [word_len,port,s,List.append_nil,Bool.true_and,word_inj.eq_iff] at h₁
  have h₂ := advance_run m (field (update m g a x)) (port f (word x) r (g::h)
    (t || g) (a.1,e,g))
  rw [show (field (update m g a x)).length = 1+p by
    rw [field,List.length_cons,word_len,add_comm]] at h₂
  refine ⟨(a.1,e,g),?_⟩
  conv_lhs at h₂ => rw [field_update,List.cons_append]
  simp only [row,field,List.cons_append,port,run,step,Option.bind_some,append_run,h₁]
  exact h₂

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.rewrite_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.cross_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.cross_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.advance_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.rewind_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.turn_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.word_len
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.word_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.word_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.field_update
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.row_run
