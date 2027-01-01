import Init

/-! Compile binary expressions to fresh six-word records. Leaf addresses
are odd value slots in the initial bank. The evaluator can use any two
operations, including addition and multiplication on marked values. -/
namespace DyadicRank.StoredWalk

inductive Expr where
  | port (j : Nat)
  | join (mul : Bool) (a b : Expr)

structure Gate where
  mul : Bool
  x : Nat
  y : Nat

abbrev Code := List Gate

def cursor (base : Nat) (t : Code) := base + 6 * t.length

def input (base j : Nat) := j % 2 = 1 ∧ j + 1 < base

def live (base : Nat) : Code → Nat → Prop
  | [], j => input base j
  | _ :: t, j => j = cursor base t + 4 ∨ live base t j

def legal (base : Nat) : Code → Prop
  | [] => True
  | g :: t => legal base t ∧ live base t g.x ∧ live base t g.y

def fits (base : Nat) : Expr → Prop
  | .port j => input base j
  | .join _ a b => fits base a ∧ fits base b

def gates : Expr → Nat
  | .port _ => 0
  | .join _ a b => gates a + gates b + 1

def emit (base : Nat) : Expr → Code → Code × Nat
  | .port j, t => (t, j)
  | .join c a b, t =>
    let u := emit base a t
    let v := emit base b u.1
    (⟨c, u.2, v.2⟩ :: v.1, cursor base v.1 + 4)

theorem end_bound {base j : Nat} {t : Code} (h : live base t j) :
    j + 1 < cursor base t := by
  induction t with
  | nil => exact h.2
  | cons g t ih =>
    rw [live] at h
    rw [show cursor base (g :: t) = cursor base t + 6 by simp [cursor, Nat.mul_succ, Nat.add_assoc]]
    rcases h with rfl | h
    · omega
    · exact Nat.lt_of_lt_of_le (ih h) (by omega)

theorem port_live {base j : Nat} (h : input base j) (t : Code) : live base t j := by
  induction t with
  | nil => exact h
  | cons g t ih => exact Or.inr ih

theorem emit_count (base : Nat) (e : Expr) (t : Code) :
    (emit base e t).1.length = t.length + gates e := by
  induction e generalizing t with
  | port => rfl
  | join c a b ia ib =>
    simp only [emit, gates, List.length_cons, ib, ia, Nat.add_assoc]

variable {K : Type} (op : Bool → K → K → K) (w : Nat → K)

def eval : Expr → K
  | .port j => w j
  | .join c a b => op c (eval a) (eval b)

def read (base : Nat) : Code → Nat → K
  | [], j => w j
  | g :: t, j =>
    if j = cursor base t + 4 then op g.mul (read base t g.x) (read base t g.y)
    else read base t j

theorem prior {base j : Nat} {t : Code} (h : live base t j) (g : Gate) :
    live base (g :: t) j ∧ read op w base (g :: t) j = read op w base t j := by
  have := end_bound h
  exact ⟨Or.inr h, ite_eq_right (by omega)⟩

theorem input_read {base j : Nat} (h : input base j) (t : Code) :
    read op w base t j = w j := by
  induction t with
  | nil => rfl
  | cons g t ih => exact (prior op w (port_live h t) g).2.trans ih

def Keeps (base : Nat) (t u : Code) :=
  ∀ j, live base t j → live base u j ∧ read op w base u j = read op w base t j

theorem emit_spec {base : Nat} {e : Expr} (he : fits base e) {t : Code} (ht : legal base t) :
    let r := emit base e t
    legal base r.1 ∧ Keeps op w base t r.1 ∧ live base r.1 r.2 ∧
      read op w base r.1 r.2 = eval op w e := by
  induction e generalizing t with
  | port j =>
    exact ⟨ht, fun _ h => ⟨h, rfl⟩, port_live he t, input_read op w he t⟩
  | join c a b ia ib =>
    obtain ⟨hl, hp, hx, ha⟩ := ia he.1 ht
    obtain ⟨hr, hq, hy, hb⟩ := ib he.2 hl
    obtain ⟨hx', hv⟩ := hq _ hx
    refine ⟨⟨hr, hx', hy⟩, ?_, Or.inl rfl, ?_⟩
    · intro j hj
      obtain ⟨hi, h₁⟩ := hp j hj
      obtain ⟨hk, h₂⟩ := hq j hi
      obtain ⟨hm, h₃⟩ := prior op w hk
        ⟨c, (emit base a t).2, (emit base b (emit base a t).1).2⟩
      exact ⟨hm, h₃.trans (h₂.trans h₁)⟩
    · simp only [emit, read, ↓reduceIte, hv, ha, hb, eval]

end DyadicRank.StoredWalk
