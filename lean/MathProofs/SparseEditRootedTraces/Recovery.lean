import MathProofs.SparseEditRootedTraces.Tournament

/-! Candidate generation from adjacency. A Boolean flag indicates pure insertions
(true) or pure deletions (false). With at most 2k labels we may try all pairs. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V : Type*} [LinearOrder V]

def cap (k : ℕ) := ((2*k).choose 2).choose k

def pairs (s : Finset V) := (s ×ˢ s).filter fun e => e.1 < e.2

theorem pairs_size (s : Finset V) : (pairs s).card = s.card.choose 2 :=
  card_product_filter_lt

theorem undo (G B : Graph V) : changes G (changes G B) = B := by
  ext e
  simp only [changes, mem_union, mem_sdiff]
  tauto

theorem distance_triangle (G A B : Graph V) :
    (changes G B).card ≤ (changes G A).card + (changes A B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e
  simp only [changes, mem_union, mem_sdiff]
  tauto

variable [Fintype V]

def deg (G : Graph V) (x : V) := (adj G x).card

theorem regular {B : Graph V} (hb : Transitive B) (x y : V) : deg B x = deg B y := by
  obtain ⟨p, rfl, hp⟩ := hb x y
  exact card_equiv p (fun z => by simp [hp])

theorem adj_mono {G B : Graph V} (h : G ⊆ B) (x : V) : adj G x ⊆ adj B x :=
  fun _ hy => mem_adj.mpr (h (mem_adj.mp hy))

def extreme (G : Graph V) (r : V) (ins : Bool) :=
  if ins then univ.inf' ⟨r, mem_univ _⟩ (deg G) else univ.sup (deg G)

def suspects (G : Graph V) (r : V) (ins : Bool) (k : ℕ) : Finset V :=
  if Fintype.card V ≤ 2*k then univ else univ.filter fun x => deg G x ≠ extreme G r ins

def oneSide (G B : Graph V) (ins : Bool) : Prop := if ins then B ⊆ G else G ⊆ B

theorem extreme_eq {G B : Graph V} (r : V) {ins : Bool} (h : oneSide G B ins)
    (hb : Transitive B) (hn : 2*(changes G B).card < Fintype.card V) (x : V) :
    extreme G r ins = deg B x := by
  obtain ⟨y, hy, he⟩ := exists_mem_notMem_of_card_lt_card
    (show (ends (changes G B)).card < (univ : Finset V).card from (ends_size _).trans_lt hn)
  have heq : deg G y = deg B x := (congrArg card (adj_same he)).trans (regular hb y x)
  cases ins
  · change G ⊆ B at h
    exact le_antisymm (Finset.sup_le fun z _ =>
      (card_le_card (adj_mono h z)).trans_eq (regular hb z x)) (heq.symm.trans_le (Finset.le_sup (f := deg G) hy))
  · change B ⊆ G at h
    exact le_antisymm ((inf'_le (deg G) hy).trans_eq heq)
      (le_inf' ⟨r, mem_univ _⟩ (deg G) fun z _ => (regular hb x z).trans_le (card_le_card (adj_mono h z)))

theorem retained {G B : Graph V} (r : V) {ins : Bool} (h : oneSide G B ins)
    (hb : Transitive B) {x y : V} (he : edge x y ∈ changes G B) :
    x ∈ suspects G r ins (changes G B).card := by
  unfold suspects
  split
  · exact mem_univ _
  next hn =>
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [extreme_eq r h hb (lt_of_not_ge hn)]
    have hn' : adj G x ≠ adj B x := by
      intro hs
      have hi : edge x y ∈ G ↔ edge x y ∈ B := by rw [← mem_adj, ← mem_adj, hs]
      simp [changes, hi] at he
    intro hc
    cases ins
    · exact hn' (eq_of_subset_of_card_le (adj_mono (show G ⊆ B from h) x) hc.ge)
    · exact hn' (eq_of_subset_of_card_le (adj_mono (show B ⊆ G from h) x) hc.le).symm

def restore (G : Graph V) (r : V) (ins : Bool) (k : ℕ) : List (Graph V) :=
  let s := suspects G r ins k
  if s.card ≤ 2*k then ((pairs s).powersetCard k).toList.map (changes G) else []

theorem restore_size (G : Graph V) (r : V) (ins : Bool) (k : ℕ) :
    (restore G r ins k).length ≤ cap k := by
  simp only [restore]
  split
  next hs =>
    rw [List.length_map, length_toList, card_powersetCard, pairs_size]
    exact Nat.choose_le_choose _ (Nat.choose_le_choose _ hs)
  next => simp

theorem restore_distance {G B : Graph V} {r : V} {ins : Bool} {k : ℕ}
    (hm : B ∈ restore G r ins k) : (changes G B).card = k := by
  simp only [restore] at hm
  split at hm
  · obtain ⟨F, hf, rfl⟩ := List.mem_map.mp hm
    rw [undo]
    exact (mem_powersetCard.mp (mem_toList.mp hf)).2
  · contradiction

theorem restore_mem {G B : Graph V} (r : V) {ins : Bool} (h : oneSide G B ins)
    (hg : Simple G) (hs : Simple B) (hb : Transitive B) :
    B ∈ restore G r ins (changes G B).card := by
  have hsize : (suspects G r ins (changes G B).card).card ≤ 2*(changes G B).card := by
    unfold suspects
    split
    next hn => simpa using hn
    next hn =>
      refine le_trans (card_le_card ?_) (ends_size _)
      intro x hx
      rw [mem_filter, extreme_eq r h hb (lt_of_not_ge hn)] at hx
      by_contra he
      exact hx.2 (congrArg card (adj_same he))
  simp only [restore, hsize, ↓reduceIte, List.mem_map, mem_toList, mem_powersetCard]
  refine ⟨changes G B, ⟨?_, rfl⟩, undo G B⟩
  intro e he
  have hl : e.1 < e.2 :=
    (mem_union.mp he).elim (fun a => hg _ (mem_sdiff.mp a).1) (fun b => hs _ (mem_sdiff.mp b).1)
  have he' : edge e.1 e.2 ∈ changes G B := by rw [canonical hl]; exact he
  exact mem_filter.mpr ⟨mem_product.mpr ⟨retained r h hb he',
    retained r h hb (by rw [edge_comm]; exact he')⟩, hl⟩

end
end SparseEdit
