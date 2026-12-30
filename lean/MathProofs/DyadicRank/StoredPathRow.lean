import MathProofs.DyadicRank.StoredPathCopy
import MathProofs.DyadicRank.StoredPathRead
import MathProofs.DyadicRank.StoredPathChain
import MathProofs.DyadicRank.RouteBlock

/-! The two words of an occupied source name a membership tree and
a linked list in scan order. A target mask is also built as a row. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Row height member)
open StoredTrie (probe node)
variable {n A p x y k : ℕ} {s t : Heap} {r : Row n}

structure RowAt (A : ℕ) (s : Heap) (r : Row n) (x y : ℕ) : Prop where
  seen : Tree A blank s (height n) r.seen x
  keys : Chain A s r.keys y
  len : r.keys.length ≤ n

theorem RowAt.keep (h : RowAt A s r x y) (g : Step A s t k) : RowAt A t r x y :=
  ⟨h.seen.keep (blank_stable A) g,h.keys.keep g,h.len⟩

theorem stable (A n : ℕ) : Stable A (RowAt (n := n) A) := fun h g => h.keep g

theorem empty (A n : ℕ) (s : Heap) : RowAt A s (Route.empty n) 0 0 :=
  ⟨.nil _,.nil,Nat.zero_le _⟩

def test (A : ℕ) (s : Heap) (p : ℕ) (v : Fin n) :=
  probe A s.mem (height n) v.val p

theorem test_spec (h : Tree A blank s (height n) r.seen p) (v : Fin n) :
    (test A s p v).1 = member r v ∧ (test A s p v).2 ≤ (height n+1)*node A :=
  StoredTrie.probe_spec (image h) _ _

def allow (A : ℕ) (s : Heap) (m : Option ℕ) (v : Fin n) :=
  match m with
  | none => (true,0)
  | some u => test A s u v

inductive FilterAt (A : ℕ) (s : Heap) : Option ℕ → (Fin n → Bool) → Prop
  | all : FilterAt A s none (fun _ => true)
  | mask {r : Row n} {p : ℕ} (h : Tree A blank s (height n) r.seen p) :
      FilterAt A s (some p) (member r)

variable {m : Option ℕ} {ok : Fin n → Bool}

theorem FilterAt.keep (h : FilterAt A s m ok) (g : Step A s t k) : FilterAt A t m ok := by
  cases h with
  | all => exact .all
  | mask h => exact .mask (h.keep (blank_stable A) g)

theorem allow_spec (h : FilterAt A s m ok) (v : Fin n) :
    (allow A s m v).1 = ok v ∧ (allow A s m v).2 ≤ (height n+1)*node A := by
  cases h with
  | all => exact ⟨rfl,Nat.zero_le _⟩
  | mask h => exact test_spec h v

theorem pair_le {a b d : ℕ} (ha : a ≤ (d+1)*node A) (hb : b ≤ (d+1)*node A) :
    a+b+1 ≤ (d+1+(d+1))*rate A := by
  have hu : node A+1 ≤ rate A := by unfold rate; omega
  have hv := Nat.mul_le_mul_left (d+1) hu
  rw [Nat.mul_add,Nat.mul_one] at hv
  rw [Nat.add_mul]
  omega

end DyadicRank.StoredPath
