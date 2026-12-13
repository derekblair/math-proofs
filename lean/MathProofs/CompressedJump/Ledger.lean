import MathProofs.CompressedJump.Query

/-! # Auditing all exponent queries made during generation -/
namespace CompressedJump.Scheduler.Work
open Batch
variable {α : Type*}

def batch (front : List α) (p : Option α) (r : α → Int) : Nat → List (Query α)
  | 0 => []
  | k+1 => ⟨front.take (k+1),p,r⟩ :: batch front p r k

theorem batch_length (front : List α) (p : Option α) (r : α → Int) (k : Nat) :
    (batch front p r k).length = k := by
  induction k <;> simp [batch, *]

theorem batch_mem (front : List α) (p : Option α) (r : α → Int) (k : Nat) :
    ∀ q ∈ batch front p r k, q.counts = r ∧ q.base.length ≤ k := by
  induction k with
  | zero => simp [batch]
  | succ k ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨rfl,by simp⟩
    · exact ⟨(ih _ hq).1,Nat.le_succ_of_le (ih _ hq).2⟩

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (types : List α) (h : α → Nat) (tie : α → α → Bool) (B N : Nat)

def win : List (Query α) → Factor α
  | [] => ([],0)
  | q :: qs =>
    let x := evaluate types h tie N q
    let y := win qs
    if span y < span x then x else y

theorem win_eq (p : Option α) (r : α → Int) :
    win types h tie N (batch (preview types h tie B p r) p r B) =
      longest types h tie B N p r := by
  dsimp only [longest]
  generalize preview types h tie B p r = front
  induction B with
  | zero => rfl
  | succ k ih => simp only [batch,win,select,evaluate_eq,ih]

theorem win_safe (all : ∀ a, a ∈ types) (qs : List (Query α)) (r : α → Int)
    (safe : Safe N h r) (valid : ∀ q ∈ qs, q.counts = r) :
    let z := win types h tie N qs
    Safe N h (shift r z.1 z.2) := by
  induction qs with
  | nil => simpa [win,shift,Safe] using safe
  | cons q qs ih =>
    have e := valid q (by simp)
    have v := preserves types h tie N q all (by rw [e];exact safe)
    rw [e] at v
    simp only [win]
    split
    · exact v
    · exact ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))

/-- Return the code and the query log. A call with positive fuel takes a
single preview and evaluates one batch, including the stopping call. -/
def audit : Nat → Option α → (α → Int) → Code α × List (Query α)
  | 0, _, _ => ([],[])
  | fuel+1, p, r =>
    let qs := batch (preview types h tie B p r) p r B
    let z := win types h tie N qs
    if span z = 0 then ([],qs)
    else
      let t := audit fuel (exitPred p z) (shift r z.1 z.2)
      (z :: t.1,qs ++ t.2)

theorem audit_eq (fuel : Nat) (p : Option α) (r : α → Int) :
    (audit types h tie B N fuel p r).1 = emit types h tie B N fuel p r := by
  induction fuel generalizing p r with
  | zero => rfl
  | succ fuel ih =>
    simp only [audit,emit,win_eq]
    split <;> simp only [ih]

def Valid (B N : Nat) (h : α → Nat) (qs : List (Query α)) :=
  ∀ q ∈ qs, Safe N h q.counts ∧ q.base.length ≤ B

theorem audit_budget (all : ∀ a, a ∈ types) (fuel : Nat) (p : Option α) (r : α → Int)
    (safe : Safe N h r) :
    let qs := (audit types h tie B N fuel p r).2
    qs.length ≤ fuel * B ∧ Valid B N h qs := by
  induction fuel generalizing p r with
  | zero => simp [audit,Valid]
  | succ k ih =>
    let front := preview types h tie B p r
    let qs := batch front p r B
    let z := win types h tie N qs
    have mem := batch_mem front p r B
    have valid : Valid B N h qs := by
      intro q hq; rw [(mem _ hq).1]; exact ⟨safe,(mem _ hq).2⟩
    have left := win_safe types h tie N all qs r safe (fun q hq => (mem _ hq).1)
    obtain ⟨l,v⟩ := ih (exitPred p z) _ left
    simp only [audit,Nat.succ_mul]
    split
    · exact ⟨by rw [batch_length];omega,valid⟩
    · refine ⟨?_,?_⟩
      · rw [List.length_append,batch_length,Nat.add_comm];exact Nat.add_le_add_right l _
      · intro q hq
        exact (List.mem_append.mp hq).elim (valid q) (v q)

end CompressedJump.Scheduler.Work
