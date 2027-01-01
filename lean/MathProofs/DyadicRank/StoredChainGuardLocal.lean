import MathProofs.DyadicRank.StoredChainLaw

/-! A strict chain of successors is determined by a single
neighbor and its row. The recursive implication decreases the
number of distinct successors, independent of the given order. -/
namespace DyadicRank.StoredChain
open Finset
open Route (Input)
variable {n : ℕ} {N : Input n} {x a : Fin n}

def degree (N : Input n) (x : Fin n) := (N x).toFinset.card

def Peels (N : Input n) (x a : Fin n) :=
  (N x).toFinset = insert a (N a).toFinset

theorem Peels.mem (h : Peels N x a) (y : Fin n) :
    y ∈ N x ↔ y = a ∨ y ∈ N a := by
  unfold Peels at h
  rw [← List.mem_toFinset,h,mem_insert,List.mem_toFinset]

theorem Peels.degree_eq (h : Peels N x a) (ha : a ∉ N a) :
    degree N x = degree N a + 1 := by
  have hn : a ∉ (N a).toFinset := fun e => ha (List.mem_toFinset.mp e)
  unfold Peels at h
  unfold degree
  rw [h,card_insert_of_notMem hn]

theorem degree_drop (h : Law N) (ha : a ∈ N x) : degree N a < degree N x := by
  have hu := card_le_card (h.inside ha)
  rw [card_insert_of_notMem (show a ∉ (N a).toFinset from
    fun e => h.1 a (List.mem_toFinset.mp e))] at hu
  exact hu

theorem peel_max (h : Law N) (ha : a ∈ N x)
    (hm : ∀ y ∈ N x, degree N y ≤ degree N a) : Peels N x a := by
  unfold Peels
  ext y
  rw [List.mem_toFinset,mem_insert,List.mem_toFinset]
  constructor
  · intro hy
    by_cases e : y = a
    · exact Or.inl e
    exact Or.inr ((h.2.2 x a y ha hy (Ne.symm e)).resolve_right
      (fun he => (not_lt.mpr (hm y hy)) (degree_drop h he)))
  · rintro (rfl | hy)
    · exact ha
    · exact h.2.1 x a y ha hy

def ChainAt (N : Input n) (x : Fin n) :=
  (∀ a y, a ∈ N x → y ∈ N a → y ∈ N x) ∧
  (∀ a y, a ∈ N x → y ∈ N x → a ≠ y → y ∈ N a ∨ a ∈ N y)

theorem extend_row (h : Peels N x a) (ha : ChainAt N a) : ChainAt N x := by
  constructor
  · intro b y hb hy
    apply (h.mem y).mpr
    right
    rcases (h.mem b).mp hb with rfl | hb
    · exact hy
    · exact ha.1 b y hb hy
  · intro b y hb hy ne
    rcases (h.mem b).mp hb with rfl | hb
    · exact Or.inl (((h.mem y).mp hy).resolve_left (Ne.symm ne))
    rcases (h.mem y).mp hy with rfl | hy
    · exact Or.inr hb
    · exact ha.2 b y hb hy ne

theorem law_of_peels (hn : ∀ x, x ∉ N x)
    (hp : ∀ x, (∃ y, y ∈ N x) → ∃ a, Peels N x a) : Law N := by
  have aux (k : ℕ) (x : Fin n) (hk : degree N x ≤ k) : ChainAt N x := by
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      by_cases h : ∃ y, y ∈ N x
      · obtain ⟨a,ha⟩ := hp x h
        have hd := ha.degree_eq (hn a)
        exact extend_row ha (ih (degree N a) (by omega) a le_rfl)
      exact ⟨fun b _ hb => (h ⟨b,hb⟩).elim,fun b _ hb => (h ⟨b,hb⟩).elim⟩
  exact ⟨hn,fun x => (aux _ x le_rfl).1,fun x => (aux _ x le_rfl).2⟩

end DyadicRank.StoredChain
