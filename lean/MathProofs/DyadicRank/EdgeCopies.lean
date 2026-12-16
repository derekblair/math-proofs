import MathProofs.DyadicRank.SieveExact
import Mathlib.Data.Fintype.Powerset

/-! A simple undirected edge set is encoded by its symmetric adjacency
relation, with both directions present. Host edges outside it are ignored.
Degree distinguishes the hubs exactly when the third spoke is present. -/
noncomputable section
namespace DyadicRank.Sieve
open Finset
variable {V : Type} [Fintype V] [LinearOrder V]

def choices (N : V → Finset V) (p : ℕ) :=
  univ.filter fun c : V × V × Finset V =>
    c.1 < c.2.1 ∧ c.2.2 ∈ powersetCard p (N c.1 ∩ N c.2.1)

def edges (c : V × V × Finset V) : Finset (V × V) :=
  let hubs : Finset V := {c.1,c.2.1}
  (hubs ×ˢ c.2.2) ∪ (c.2.2 ×ˢ hubs)

def edgeSets (N : V → Finset V) (p : ℕ) := (choices N p).image edges

theorem choices_card (N : V → Finset V) (p : ℕ) : (choices N p).card = copies N p := by
  rw [choices, card_filter, Fintype.sum_prod_type, copies]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  by_cases h : x < y
  · simp only [h, true_and, ite_true, ← card_filter]
    congr 1
    ext z
    simp
  · simp [h]

def neighbors (E : Finset (V × V)) (x : V) := univ.filter fun y => (x,y) ∈ E

theorem at_hub {N : V → Finset V} (hn : ∀ x, x ∉ N x) {p : ℕ}
    {x y : V} {s : Finset V} (h : (x,y,s) ∈ choices N p) {a : V} (ha : a = x ∨ a = y) :
    neighbors (edges (x,y,s)) a = s := by
  have hs := (mem_powersetCard.mp (mem_filter.mp h).2.2).1
  have he : a ∉ s := by
    intro ht
    obtain ⟨hx,hy⟩ := mem_inter.mp (hs ht)
    rcases ha with rfl | rfl
    · exact hn _ hx
    · exact hn _ hy
  ext z
  simp [neighbors, edges, ha, he]

theorem hubs {N : V → Finset V} (hn : ∀ x, x ∉ N x) {p : ℕ} (hp : 3 ≤ p)
    {x y : V} {s : Finset V} (h : (x,y,s) ∈ choices N p) (a : V) :
    3 ≤ (neighbors (edges (x,y,s)) a).card ↔ a = x ∨ a = y := by
  by_cases ha : a = x ∨ a = y
  · rw [at_hub hn h ha, (mem_powersetCard.mp (mem_filter.mp h).2.2).2]
    exact iff_of_true hp ha
  have hs : neighbors (edges (x,y,s)) a ⊆ ({x,y} : Finset V) := by
    intro t ht
    simp only [neighbors, edges, mem_filter, mem_union, mem_product, mem_insert,
      mem_singleton] at ht ⊢
    exact (ht.2.resolve_left (fun e => ha e.1)).2
  have hc := (card_le_card hs).trans (card_insert_le x {y})
  rw [card_singleton] at hc
  exact iff_of_false (by omega) ha

theorem edges_inj {N : V → Finset V} (hn : ∀ x, x ∉ N x) {p : ℕ} (hp : 3 ≤ p) :
    Set.InjOn (edges (V := V)) ↑(choices N p) := by
  rintro ⟨x,y,s⟩ h ⟨a,b,t⟩ k he
  have hxy : x < y := (mem_filter.mp h).2.1
  have hab : a < b := (mem_filter.mp k).2.1
  have eq (z : V) : (z = x ∨ z = y) ↔ (z = a ∨ z = b) := by
    rw [← hubs hn hp h, he, hubs hn hp k]
  have hx := (eq x).mp (Or.inl rfl)
  have ha := (eq a).mpr (Or.inl rfl)
  have ex : x = a := by rcases hx with h₁|h₁ <;> rcases ha with h₂|h₂ <;> order
  subst a
  have ey := ((eq y).mp (Or.inr rfl)).resolve_left hxy.ne'
  subst b
  have es : s = t := by
    rw [← at_hub hn h (Or.inl (rfl : x = x)), he, at_hub hn k (Or.inl rfl)]
  rw [es]

theorem normalized_edges (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) (hp : 3 ≤ p) :
    normalized o N R p = (edgeSets (fun x => (N x).toFinset) p).card := by
  rw [normalized_eq o N hn hs, ← choices_card, edgeSets,
    card_image_iff.mpr (edges_inj (by simpa using hn) hp)]

end DyadicRank.Sieve
