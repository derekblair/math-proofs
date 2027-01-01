import MathProofs.HasseJump.BagLeafComposeGuide
import MathProofs.HasseJump.BagLeafSmallWitness
import MathProofs.HasseJump.BagLeafCompact
import MathProofs.HasseJump.BagLeafPriceTable

/-! # Reading a joint witness at a prescribed combined root

Use precomputed cut prices and the compact list. Once a record is
selected, rerun the directional reader on the entire induced region.
This recovers the requested target and root, but can change internal
bags. No fast local decoder is assumed.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P : Area n}
  {d : GuideTree n} {s : Offer n} {p : Receipt n}

def rates (G : Fin n → Fin n → Bool) : Prices n :=
  fun D S => Price.cached (Price.table G D S)

theorem rates_bound (G : Fin n → Fin n → Bool) (D S : Area n) :
    ∀ C ⊆ S, rates G D S C ≤ Price.price G D S ∅ := by
  intro C sub
  rw [rates,Price.cached,Price.fetch_eq G D sub]
  exact Price.price_anti (empty_subset _)

def offered (G : Fin n → Fin n → Bool) (k : ℕ) :=
  guideRecords G k (rates G) Edit.compact

def readOffer (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n)
    (P : Area n) (s : Offer n) :=
  if s ∈ offered G k d P then smallAt G d.names (P ∩ d.bag) k s.1 s.2 d.names else none

theorem readOffer_iff (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P) :
    (∃ p, readOffer G k d P s = some p) ↔ s ∈ offered G k d P := by
  unfold readOffer
  split
  · rename_i m
    obtain ⟨g,h,f,root⟩ := guide_sound sym link lift inside m
    rw [smallAt_complete sym,directional_eq sym]
    exact iff_of_true ((Leaf.mem_roots sym).mpr ⟨g,f,h.linked,h.names,h.cover,root⟩) m
  rename_i miss
  simp [miss]

theorem readOffer_some (sym : ∀ i j, G i j = G j i) (h : readOffer G k d P s = some p) :
    Realization G d.names (P ∩ d.bag) k s.1 p ∧ p.tree.bag = s.2 := by
  unfold readOffer at h
  split at h
  · exact smallAt_result sym h
  cases h

theorem read_top (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G) (m : s ∈ offered G k d ∅) :
    ∃ p, readOffer G k d ∅ s = some p ∧ p.tree.bag = s.2 ∧
      Whole G univ k p.tree := by
  have inside : d.Inside G ∅ := fun x hx y e =>
    edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  obtain ⟨p,h⟩ := (readOffer_iff sym link (by simp) inside).mpr m
  obtain ⟨⟨_,_,_,_,l,n,c,f⟩,b⟩ := readOffer_some sym h
  exact ⟨p,h,b,l,n.trans all,c,f⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
