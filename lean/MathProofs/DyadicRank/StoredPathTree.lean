import MathProofs.DyadicRank.StoredPathSpace

/-! At a terminal both words are available to the payload. At every
positive remaining depth a nonzero address has two child pointers. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Trie)
open StoredTrie (Cell follow follow_cell node)
variable {α : Type} {A k d p : ℕ} {s t : Heap}

abbrev Payload (α : Type) := Heap → α → ℕ → ℕ → Prop

def Stable (A : ℕ) (R : Payload α) :=
  ∀ {s t k v x y}, R s v x y → Step A s t k → R t v x y

inductive Tree (A : ℕ) (R : Payload α) (s : Heap) : ℕ → Trie α → ℕ → Prop
  | nil (d : ℕ) : Tree A R s d .nil 0
  | leaf {v : α} {p x y : ℕ} (h : Cell A s.endPos s.mem p x y 1) (hv : R s v x y) :
      Tree A R s 0 (.leaf v) p
  | fork {d p x y : ℕ} {l r : Trie α} (h : Cell A s.endPos s.mem p x y 0)
      (hl : Tree A R s d l x) (hr : Tree A R s d r y) :
      Tree A R s (d+1) (.fork l r) p

variable {R : Payload α} {b : Trie α}

theorem Tree.fits (h : Tree A R s d b p) : p < 2^A := by
  cases h with
  | nil => exact Nat.two_pow_pos _
  | leaf h _ => exact (Nat.le_add_right _ _).trans_lt h.fits
  | fork h _ _ => exact (Nat.le_add_right _ _).trans_lt h.fits

theorem Tree.keep (h : Tree A R s d b p) (hr : Stable A R) (g : Step A s t k) :
    Tree A R t d b p := by
  induction h with
  | nil => exact .nil _
  | leaf h hv => exact .leaf (h.preserve g.edit g.up) (hr hv g)
  | fork h _ _ il ir => exact .fork (h.preserve g.edit g.up) il ir

theorem child (h : Tree A R s (d+1) b p) (j : ℕ) :
    let z := follow A s.mem p j
    Tree A R s d (if j%2 = 0 then b.lo else b.hi) z.1 ∧ z.2 ≤ node A := by
  have hv : A+1+(1+StoredTrie.fee A A) ≤ node A :=
    Nat.add_le_add_left (le_max_left _ _) _
  cases h with
  | nil =>
    simp only [follow,Bits.zeroTest_spec A (Nat.two_pow_pos A),decide_true,ite_true,
      Trie.lo,Trie.hi,ite_self]
    exact ⟨.nil _,(Nat.le_add_right _ _).trans hv⟩
  | fork h hl hr =>
    simp only [follow_cell h,Trie.lo,Trie.hi]
    exact ⟨by split <;> assumption,hv⟩

theorem children (h : Tree A R s (d+1) b p) :
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    Tree A R s d b.lo l.1 ∧ Tree A R s d b.hi r.1 ∧ l.2+r.2 ≤ 2*node A := by
  obtain ⟨il,cl⟩ := child h 0
  obtain ⟨ir,cr⟩ := child h 1
  exact ⟨il,ir,by rw [two_mul]; exact Nat.add_le_add cl cr⟩

end DyadicRank.StoredPath
