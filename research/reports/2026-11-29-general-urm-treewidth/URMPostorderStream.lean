import URMPostorderCodec

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream

/-- The first four opcodes consume one bit each. The last emits a bit
from a four-entry truth table, gated by the live flag. -/
inductive Op where
  | copy | tag | take | sign
  | put (a b c d : Bool)

abbrev Reg := Bool × Bool × Bool

def choose {α : Type} (r : Reg) (a b c d : α) : α :=
  if r.2.1 then (if r.2.2 then d else c) else (if r.2.2 then b else a)

abbrev Port := List Bool × List Bool × Reg

def step : Op → Port → Option Port
  | .put a b c d, (xs,ys,r) => some (xs,(r.1 && choose r a b c d) :: ys,r)
  | .copy, (x::xs,ys,r) => some (xs,x::ys,r)
  | .tag, (x::xs,ys,r) => some (xs,x::ys,x,r.2)
  | .take, (x::xs,ys,r) => some (xs,ys,r.1,x,r.2.2)
  | .sign, (x::xs,ys,r) => some (xs,ys,r.1,r.2.1,x)
  | _, _ => none

def run : List Op → Port → Option Port
  | [],p => some p
  | x::xs,p => (step x p).bind (run xs)

theorem run_append (xs ys : List Op) (p : Port) :
    run (xs ++ ys) p = (run xs p).bind (run ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,Option.bind_assoc,ih]

/-- Three opcode bits and four literal bits suffice. -/
def encode : Op → (Bool × Bool × Bool) × Bool × Bool × Bool × Bool
  | .copy => ((false,false,false),false,false,false,false)
  | .tag => ((false,false,true),false,false,false,false)
  | .take => ((false,true,false),false,false,false,false)
  | .sign => ((false,true,true),false,false,false,false)
  | .put a b c d => ((true,false,false),a,b,c,d)

theorem encode_inj : Function.Injective encode := by
  intro x y
  cases x <;> cases y <;> simp [encode]

/-- The output tape is stored newest bit first. -/
def Sends (code : List Op) (input output : List Bool) : Prop :=
  ∀ tail prev r, ∃ s, run code (input ++ tail,prev,r) =
    some (tail,output.reverse ++ prev,s)

theorem Sends.thenDo {x y : List Op} {a b c d : List Bool}
    (h : Sends x a b) (k : Sends y c d) : Sends (x ++ y) (a ++ c) (b ++ d) := by
  intro tail prev r
  obtain ⟨s,e⟩ := h (c ++ tail) prev r
  obtain ⟨u,f⟩ := k tail (b.reverse ++ prev) s
  exact ⟨u,by rw [List.append_assoc,run_append,e,Option.bind_some,List.reverse_append,
    List.append_assoc]; exact f⟩

theorem copies (xs tail prev : List Bool) (r : Reg) :
    run (List.replicate xs.length .copy) (xs ++ tail,prev,r) =
      some (tail,xs.reverse ++ prev,r) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,run,step,Option.bind_some,
      ih,List.reverse_cons,List.append_assoc,List.nil_append]

theorem tapes {xs : List Op} {p q : Port} (h : run xs p = some q) :
    q.1.length ≤ p.1.length ∧ p.2.1.length ≤ q.2.1.length := by
  induction xs generalizing p with
  | nil => rw [run,Option.some.injEq] at h; subst q; exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    rw [run] at h
    obtain ⟨u,hu,he⟩ := Option.bind_eq_some_iff.mp h
    have one : u.1.length ≤ p.1.length ∧ p.2.1.length ≤ u.2.1.length := by
      rcases p with ⟨_|⟨v,vs⟩,ys,r⟩ <;> cases x <;> simp [step] at hu <;> subst u <;> simp
    exact ⟨(ih he).1.trans one.1,one.2.trans (ih he).2⟩

/-- Count remaining seven-bit instructions, three register bits and
both tapes, including their unconsumed input and accumulated output. -/
def live (xs : List Op) (p : Port) := 7*xs.length + 3 + p.1.length + p.2.1.length

theorem prefix_space {xs ys : List Op} {p q u : Port}
    (h : run (xs ++ ys) p = some q) (k : run xs p = some u) :
    live ys u ≤ 7*(xs ++ ys).length + 3 + p.1.length + q.2.1.length := by
  rw [run_append,k,Option.bind_some] at h
  have := (tapes h).2
  have := (tapes k).1
  rw [live,List.length_append]
  omega

variable {α β γ δ : Type} {m n l k : ℕ}

def Converts (a : Codec α m) (b : Codec β n) (f : α → β) (code : List Op) : Prop :=
  code.length ≤ m+n ∧ ∀ x, Sends code (a.write x) (b.write (f x))

theorem identity (a : Codec α m) : Converts a a id (List.replicate m .copy) := by
  refine ⟨by simp,fun x tail prev r => ⟨r,?_⟩⟩
  simpa only [a.fixed,id_eq] using copies (a.write x) tail prev r

theorem Converts.pair {a : Codec α m} {b : Codec β n} {c : Codec γ l} {d : Codec δ k}
    {f : α → β} {g : γ → δ} {x y : List Op}
    (h : Converts a b f x) (j : Converts c d g y) :
    Converts (a.both c) (b.both d) (fun p => (f p.1,g p.2)) (x ++ y) := by
  refine ⟨?_,fun p => (h.2 p.1).thenDo (j.2 p.2)⟩
  rw [List.length_append]
  have := h.1
  have := j.1
  omega

def times (xs : List Op) : ℕ → List Op
  | 0 => []
  | i+1 => xs ++ times xs i

theorem Converts.vector {a : Codec α m} {b : Codec β n} {f : α → β} {x : List Op}
    (h : Converts a b f x) (i : ℕ) :
    Converts (Codec.vector i a) (Codec.vector i b) (fun v j => f (v j)) (times x i) := by
  induction i with
  | zero =>
    refine ⟨by simp [times],?_⟩
    intro v
    have empty {u : Type} {l : ℕ} (c : Codec u l) (w : Fin 0 → u) :
        (Codec.vector 0 c).write w = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Codec.fixed,zero_mul])
    rw [empty,empty]
    exact fun _ _ r => ⟨r,rfl⟩
  | succ i ih =>
    have split {u : Type} {l : ℕ} (c : Codec u l) (w : Fin (i+1) → u) :
        (Codec.vector (i+1) c).write w =
          c.write (w 0) ++ (Codec.vector i c).write (fun j => w j.succ) := by
      have cast_write {α : Type} {m n : ℕ} (e : m = n) (z : Codec α n) :
          (Eq.mpr (congrArg (Codec α) e) z).write = z.write := by subst n; rfl
      let z := (c.both (Codec.vector i c)).via (fun f : Fin (i+1) → u =>
        (f 0,fun j => f j.succ)) Codec.prepend Codec.prepend_split
      have e : (i+1)*l = l+i*l := by rw [Nat.succ_mul,add_comm]
      exact congrFun (cast_write e z) w
    refine ⟨?_,fun v => ?_⟩
    · rw [times,List.length_append,Nat.succ_mul,Nat.succ_mul]
      have := h.1
      have := ih.1
      omega
    · rw [split,split]
      exact (h.2 (v 0)).thenDo (ih.2 (fun j => v j.succ))

theorem Converts.index {a : Codec α m} {b : Codec β n} {f : α → β} {x : List Op}
    (h : Converts a b f x) (e : γ ≃ Fin k) :
    Converts (Codec.byIndex e a) (Codec.byIndex e b) (fun v j => f (v j)) (times x k) :=
  ⟨(h.vector k).1,fun v => (h.vector k).2 (v ∘ e.symm)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.run_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.encode_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.Sends.thenDo
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.copies
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.prefix_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.identity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.Converts.pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.Converts.vector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.Converts.index
