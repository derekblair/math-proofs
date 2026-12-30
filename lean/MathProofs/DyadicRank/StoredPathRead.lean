import MathProofs.DyadicRank.StoredPathTree

/-! Open a record in a fixed-depth trie. Return a separate presence
flag even when both payload words vanish. The dictionary used for
membership has two zero words in every occupied terminal. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Trie)
open StoredTrie (terminal follow node terminal_cell follow_cell Image)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {α : Type} {A d p : ℕ} {s : Heap} {R : Payload α} {b : Trie α}

def blank : Payload Unit := fun _ _ x y => x = 0 ∧ y = 0

theorem blank_stable (A : ℕ) : Stable A blank := fun h _ => h

theorem image {u : Trie Unit} (h : Tree A blank s d u p) : Image A s.endPos s.mem u p := by
  induction h with
  | nil => exact .nil
  | leaf h hv =>
    obtain ⟨rfl,rfl⟩ := hv
    exact .leaf _ h
  | fork h _ _ il ir => exact .fork h il ir

def get (A : ℕ) (m : Bank) : ℕ → ℕ → ℕ → (Bool × ℕ × ℕ) × ℕ
  | 0, _, p =>
    let z := terminal A m p
    let a := follow A m p 0
    let b := follow A m p 1
    ((z.1,a.1,b.1),z.2+a.2+b.2)
  | d+1, j, p =>
    let a := follow A m p j
    let t := get A m d (j/2) a.1
    (t.1,a.2+t.2)

def Matches (R : Payload α) (s : Heap) : Option α → Bool × ℕ × ℕ → Prop
  | none, z => z = (false,0,0)
  | some v, z => z.1 = true ∧ R s v z.2.1 z.2.2

theorem get_spec (h : Tree A R s d b p) (j : ℕ) :
    let z := get A s.mem d j p
    Matches R s (Trie.read d j b).1 z.1 ∧ z.2 ≤ (d+3)*node A := by
  induction d generalizing b p j with
  | zero =>
    have hu : A+1+StoredTrie.fee A 1 ≤ node A := Nat.add_le_add_left (le_max_right _ _) _
    have hv : A+1+(1+StoredTrie.fee A A) ≤ node A :=
      Nat.add_le_add_left (le_max_left _ _) _
    cases h with
    | nil =>
      simp only [get,terminal,follow,Bits.zeroTest_spec A (Nat.two_pow_pos A),decide_true,
        ite_true]
      exact ⟨rfl,by omega⟩
    | leaf h hr =>
      simp only [get,terminal_cell h,follow_cell h]
      exact ⟨⟨rfl,hr⟩,by omega⟩
  | succ d ih =>
    obtain ⟨ht,hc⟩ := child h j
    obtain ⟨he,hf⟩ := ih ht (j/2)
    simp only [get,Trie.read]
    rw [show d+1+3 = d+3+1 by omega,Nat.succ_mul,Nat.add_comm (_*node A)]
    exact ⟨he,Nat.add_le_add hc hf⟩

end DyadicRank.StoredPath
