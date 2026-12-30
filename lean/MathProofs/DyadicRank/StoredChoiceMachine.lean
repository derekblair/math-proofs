import MathProofs.DyadicRank.StoredChoiceStream

/-! No tree and no return addresses. The head of the stack is the
most recent digit. On return it moves to the resume register.
Only a leaf reads the whole stack. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program)
open StoredPulse (Event gates)

inductive Phase where
  | enter (j : ℕ) (xs : List ℕ)
  | back (j : ℕ) (xs : List ℕ)
  | resume (j d : ℕ) (xs : List ℕ)

def Fits (p j : ℕ) (xs : List ℕ) : Prop :=
  xs.length+j = p ∧ ∀ i ∈ xs, i < p

def valid (p : ℕ) : Phase → Prop
  | .enter j xs | .back j xs => Fits p j xs
  | .resume j d xs => Fits p j (d::xs)

theorem Fits.push {p j d : ℕ} {xs : List ℕ} (h : Fits p (j+1) xs) (hd : d ≤ j) :
    Fits p j (d::xs) := by
  obtain ⟨ha,hb⟩ := h
  refine ⟨by rw [List.length_cons]; omega,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · omega
  · exact hb i hi

theorem Fits.space {p j : ℕ} {xs : List ℕ} (h : Fits p j xs) :
    xs.length * Batch.bits p ≤ p * Batch.bits p ∧
      ∀ i ∈ xs, i < 2^Batch.bits p :=
  ⟨Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans_eq h.1),
    fun i hi => (h.2 i hi).trans (Batch.lt_two_pow p)⟩

structure Rates where
  tick : ℕ
  access : ℕ
  leaf : ℕ

def leg (r : Rates) := r.tick + r.access

variable {n p : ℕ}

/-- Each transition emits one chunk. The only stopping state on
the generated path is a return with an empty stack. -/
def tick (G : List ℕ → Program n p) (r : Rates) :
    Phase → Option (Phase × List (Event n p) × ℕ)
  | .enter 0 xs => some (.back 0 xs,gates (G xs).code,r.tick+r.leaf)
  | .enter (j+1) xs => some (.enter j (j::xs),[],leg r)
  | .back _ [] => none
  | .back j (d::xs) =>
    let out : List (Event n p) := if d = j then [.up] ++ gates (StoredPad.empty n p).code
               else [.down] ++ addTail n p 0
    some (.resume j d xs,out,leg r)
  | .resume j 0 xs => some (.back (j+1) xs,negTail n p 0 ++ [.down] ++ addTail n p 0,r.tick)
  | .resume j (d+1) xs => some (.enter j (d::xs),[.up],leg r)

/-- The transition function specifies all output and price data.
Each step requires a stack and register within the arity bound. -/
inductive Runs (G : List ℕ → Program n p) (r : Rates) :
    Phase → Phase → List (Event n p) → ℕ → Prop
  | one {s t es c} : valid p s → tick G r s = some (t,es,c) → Runs G r s t es c
  | join {s t u es fs c d} :
      Runs G r s t es c → Runs G r t u fs d → Runs G r s u (es ++ fs) (c+d)

def bill (r : Rates) : ℕ → ℕ
  | 0 => r.tick+r.leaf
  | j+1 => r.tick + (j+1)*(leg r+bill r j+leg r)

def inside : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + (j+1)*inside j

def edges : ℕ → ℕ
  | 0 => 0
  | j+1 => (j+1)*(edges j + 1)

theorem edges_eq (j : ℕ) : edges j + 1 = inside j + j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [edges,inside,Nat.factorial_succ,ih]
    ring

theorem bill_eq (r : Rates) (j : ℕ) :
    bill r j = (3*edges j + 1)*r.tick + 2*edges j*r.access + j.factorial*r.leaf := by
  induction j with
  | zero => simp [bill,edges]
  | succ j ih =>
    rw [bill,edges,Nat.factorial_succ,ih,leg]
    ring

end DyadicRank.StoredChoice
