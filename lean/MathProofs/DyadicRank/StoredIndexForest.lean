import MathProofs.DyadicRank.StoredTrieProbe
import MathProofs.DyadicRank.StoredFlatHost

/-! Append all the tries to one bank. Store a root even for an empty
trie. Every earlier pointer remains valid in the final bank. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Route (Trie)
open StoredTrie (Image stride buildRate)
open StoredFlat (nodes)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A c e : ℕ} {m : Bank}

def forest (A : ℕ) : List (Trie Unit) → ℕ → Bank → List ℕ × Bank × ℕ
  | [], _, m => ([],m,0)
  | t::ts, c, m =>
    let a := StoredTrie.write A t c m
    let b := forest A ts a.next a.mem
    (a.root::b.1,b.2.1,a.fee+b.2.2)

theorem forest_spec (ts : List (Trie Unit)) (hc : 0 < c)
    (hm : c+nodes ts*stride A ≤ m.size) (ha : c+nodes ts*stride A < 2^A) :
    let z := forest A ts c m
    let k := c+nodes ts*stride A
    List.Forall₂ (Image A k z.2.1) ts z.1 ∧ Window c k m z.2.1 ∧
      z.2.2 = nodes ts * buildRate A := by
  induction ts generalizing c m with
  | nil =>
    simp only [forest,nodes,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨.nil,Window.refl _ _ _,trivial⟩
  | cons t ts ih =>
    have he : nodes (t::ts) = t.size + nodes ts := rfl
    rw [he,Nat.add_mul,← Nat.add_assoc] at hm ha
    obtain ⟨hp,hi,hw,hf⟩ := StoredTrie.write_spec (A := A) (m := m) t hc
      (by omega) (by omega)
    obtain ⟨hj,hv,hg⟩ := ih (by omega : 0 < c+t.size*stride A)
      (hm.trans_eq hw.size.symm) ha
    dsimp only [forest]
    rw [hp,he,Nat.add_mul,← Nat.add_assoc,hf,hg,Nat.add_mul]
    exact ⟨.cons (hi.preserve hv (Nat.le_add_right _ _)) hj,
      (hw.widen le_rfl (Nat.le_add_right _ _)).trans
        (hv.widen (Nat.le_add_right _ _) le_rfl),rfl⟩

theorem roots_fit {rs : List ℕ} {ts : List (Trie Unit)}
    (h : List.Forall₂ (Image A e m) ts rs) : ∀ i ∈ rs, i < 2^A := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · exact h.lt
    · exact ih _ ht

end DyadicRank.StoredIndex
