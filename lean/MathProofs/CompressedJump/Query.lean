import MathProofs.CompressedJump.Division

/-! # An exponent evaluator exposing its division rows and trial powers -/
namespace CompressedJump.Scheduler.Work
open Batch
variable {α : Type*}

structure Query (α : Type*) where
  base : List α
  previous : Option α
  counts : α → Int

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (types : List α) (h : α → Nat) (tie : α → α → Bool) (N : Nat)
    (q : Query α)

def constraints := comparisons types h tie q.counts q.base (last q.previous q.base) q.base

def rows := stock types q.counts q.base ++ constraints types h tie q

def trials :=
  let m := min (reduce N (stock types q.counts q.base))
    (reduce N (constraints types h tie q) + 2)
  [m,m-1,1]

def evaluate : Factor α :=
  (q.base, ((trials types h tie N q).find?
    (accepts types h tie q.previous q.counts q.base)).getD 0)

theorem trials_eq :
    trials types h tie N q =
      let m := bound types h tie N q.previous q.counts q.base
      [m,m-1,1] := by
  simp only [trials,constraints,stock_eq,comparisons_eq,bound]

theorem evaluate_eq :
    evaluate types h tie N q =
      (q.base,exponent types h tie N q.previous q.counts q.base) := by
  rw [evaluate,trials_eq]
  simp only [List.find?_cons,List.find?_nil,exponent]
  generalize bound types h tie N q.previous q.counts q.base = m
  let t := accepts types h tie q.previous q.counts q.base
  cases e : t m <;> cases f : t (m-1) <;> cases g : t 1 <;>
    simp only [t] at e f g <;> simp [e,f,g]

theorem rows_size :
    (rows types h tie q).length = (q.base.length + 1) * types.length := by
  simp [rows,stock,constraints,comparisons_size,Nat.succ_mul,Nat.add_comm]

theorem rows_bound (ok : Safe N h q.counts) :
    ∀ d ∈ rows types h tie q, Sized q.base.length N d := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact stock_size types h _ _ ok d hd
  exact comparisons_bound types h tie _ _ _ _ (fun a => by simpa using ok a) d hd

theorem trials_bound :
    (trials types h tie N q).length = 3 ∧
    ∀ n ∈ trials types h tie N q, n ≤ N+1 := by
  have lim : reduce N (stock types q.counts q.base) ≤ N :=
    (le_cap.mp (le_refl (reduce N (stock types q.counts q.base)))).1
  simp only [trials,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil]
  constructor
  · trivial
  · rintro n (rfl | rfl | rfl | hn) <;> first | contradiction | omega

theorem preserves (all : ∀ a, a ∈ types) (ok : Safe N h q.counts) :
    let z := evaluate types h tie N q
    Safe N h (shift q.counts z.1 z.2) := by
  intro z a
  have le := ok a
  have upper (n : Nat) : (h a : Int) + shift q.counts q.base n a ≤ N := by
    have := Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (q.base.count a))
    unfold shift; omega
  refine ⟨?_,upper z.2⟩
  dsimp only [z,evaluate]
  cases e : (trials types h tie N q).find? (accepts types h tie q.previous q.counts q.base) with
  | none => simpa [shift] using le.1
  | some n =>
    have valid := List.find?_some e
    rw [accepts,Bool.and_eq_true,List.all_eq_true] at valid
    have := of_decide_eq_true (valid.1 a (all a))
    simp only [Option.getD_some,shift]; omega

end CompressedJump.Scheduler.Work
