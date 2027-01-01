import MathProofs.HasseJump.CountProgram

/-! # Stable references for signed sums of products

Name cells in order of creation, starting with minus one and one. Convert
to newest-first addresses only when emitting a line. Each stored row has
two names, for its value and its negative. A negative contribution then
costs the same one product as a positive one.
-/

namespace HasseJump.CountProgram.Builder

abbrev Names := ℕ × ℕ
abbrev Batch (α : Type) := Plan × (α → Names)

def addr (p : Plan) (i : ℕ) := p.length + 1 - i

def relative (p : Plan) (l : Line) : Line :=
  l.map fun e => (addr p e.1,addr p e.2)

def Holds (p : Plan) (i : ℕ) (z : ℤ) : Prop :=
  i ≤ p.length + 1 ∧ (integers p).getD (addr p i) 0 = z

def Keeps (p q : Plan) : Prop := ∀ i z, Holds p i z → Holds q i z

def Signed (p : Plan) (a : Names) (z : ℤ) : Prop :=
  Holds p a.1 z ∧ Holds p a.2 (-z)

/-- Siblings and earlier rows may be emitted between naming the cells
and using them in a line. -/
def Denotes (p : Plan) (l : Line) (z : ℤ) : Prop :=
  ∀ q, Keeps p q → integerLine (integers q) (relative q l) = z

variable {p q r : Plan} {a b : Names} {x y : ℤ} {l t : Line}

theorem Keeps.refl (p : Plan) : Keeps p p := fun _ _ h => h

theorem Keeps.trans (u : Keeps p q) (v : Keeps q r) : Keeps p r :=
  fun i z h => v i z (u i z h)

theorem Signed.keep (h : Signed p a x) (u : Keeps p q) : Signed q a x :=
  ⟨u _ _ h.1,u _ _ h.2⟩

theorem zero (p : Plan) : Denotes p [] 0 := by
  intro q _
  simp [integerLine,relative]

theorem Denotes.add (h : Denotes p l x) (k : Denotes p t y) : Denotes p (l ++ t) (x+y) := by
  intro q u
  rw [← h q u,← k q u]
  simp only [integerLine,relative,List.map_append,List.sum_append]

theorem product {i j : ℕ} (h : Holds p i x) (k : Holds p j y) :
    Denotes p [(i,j)] (x*y) := by
  intro q u
  simp only [integerLine,relative,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,(u _ _ h).2,(u _ _ k).2]

def term (a b : Names) (d : ℤ) : Line :=
  [(if d = 1 then a.1 else a.2,b.1)]

theorem term_spec (h : Signed p a x) (k : Signed p b y) {d : ℤ} (hd : |d| = 1) :
    Denotes p (term a b d) (d * (x*y)) := by
  rcases le_total 0 d with e|e
  · rw [abs_of_nonneg e] at hd
    rw [hd,one_mul]
    exact product h.1 k.1
  · rw [abs_of_nonpos e] at hd
    rw [show d = -1 by omega,neg_one_mul,← neg_mul]
    exact product h.2 k.1

variable {α : Type}

theorem collect (xs : List α) (f : α → Line) (g : α → ℤ) (c : ℤ)
    (h : ∀ u ∈ xs, Denotes p (f u) (c * g u)) :
    Denotes p (xs.flatMap f) (c * (xs.map g).sum) := by
  induction xs with
  | nil =>
    rw [List.flatMap_nil,List.map_nil,List.sum_nil,mul_zero]
    exact zero _
  | cons u us ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,mul_add]
    exact (h u List.mem_cons_self).add (ih fun v m => h v (List.mem_cons_of_mem u m))

def write (p : Plan) (l : Line) := p ++ [relative p l]

private theorem written (p : Plan) (l : Line) :
    integers (write p l) = integerLine (integers p) (relative p l) :: integers p := by
  simp only [integers,write,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem write_length (p : Plan) (l : Line) : (write p l).length = p.length+1 := by
  simp [write]

theorem keep_write (p : Plan) (l : Line) : Keeps p (write p l) := by
  rintro i z ⟨le,eq⟩
  have pos : addr (write p l) i = addr p i + 1 := by
    unfold addr
    rw [write_length]
    omega
  exact ⟨by rw [write_length]; omega,by rw [written,pos,List.getD_cons_succ,eq]⟩

theorem new_cell (h : Denotes p l x) : Holds (write p l) (p.length+2) x := by
  have pos : addr (write p l) (p.length+2) = 0 := by
    rw [addr,write_length]
    omega
  refine ⟨(congrArg Nat.succ (write_length p l)).ge,?_⟩
  rw [written,pos,List.getD_cons_zero]
  exact h p (Keeps.refl p)

def names (p : Plan) : Names := (p.length+2,p.length+3)

def save (p : Plan) (l : Line) := write (write p l) [(0,p.length+2)]

theorem keep_save (p : Plan) (l : Line) : Keeps p (save p l) :=
  (keep_write p l).trans (keep_write _ _)

theorem saved (base : Keeps [] p) (h : Denotes p l x) :
    Signed (save p l) (names p) x := by
  have pos := new_cell h
  have neg : Holds (write p l) 0 (-1) :=
    (base.trans (keep_write p l)) 0 (-1) ⟨by decide,rfl⟩
  have m := new_cell (product neg pos)
  rw [write_length,neg_one_mul] at m
  exact ⟨keep_write _ _ _ _ pos,m⟩

variable [DecidableEq α]

/-- Emit the tail first. Equal keys have equal lines, so no assumption
about enumeration order or absence of duplicates is needed. -/
def batch (p : Plan) (f : α → Line) : List α → Batch α
  | [] => (p,fun _ => (1,0))
  | u :: us =>
    let b := batch p f us
    (save b.1 (f u),fun v => if v = u then names b.1 else b.2 v)

theorem keep_batch (p : Plan) (f : α → Line) (xs : List α) :
    Keeps p (batch p f xs).1 := by
  induction xs with
  | nil => exact Keeps.refl p
  | cons u us ih => exact ih.trans (keep_save _ (f u))

theorem batch_spec (base : Keeps [] p) (f : α → Line) (g : α → ℤ) (xs : List α)
    (h : ∀ u, Denotes p (f u) (g u)) :
    ∀ u ∈ xs, Signed (batch p f xs).1 ((batch p f xs).2 u) (g u) := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    intro u hu
    simp only [batch]
    by_cases e : u = v
    · subst u
      rw [ite_eq_left rfl]
      have k := keep_batch p f vs
      exact saved (base.trans k) (fun q t => h v q (k.trans t))
    · rw [ite_eq_right e]
      exact (ih u ((List.mem_cons.mp hu).resolve_left e)).keep (keep_save _ _)

end HasseJump.CountProgram.Builder
