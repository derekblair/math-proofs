import MathProofs.DyadicRank.StoredHeadRead

/-! One cached read per candidate supplies both the minimum pass
and the hit test. Even a row which ended earlier pays for a read. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (readWord inputCost)
open StoredStream (heads test peel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} {n A : ℕ} {d : Bank} {c : I → Option (Word A)} {L : I → List (Fin n)}

def Ready (d : Bank) (c : I → Option (Word A)) (L : I → List (Fin n)) :=
  ∀ i, Points d (c i) (L i)

def peek (n : ℕ) (d : Bank) (c : I → Option (Word A)) := fun i => look n d (c i)

theorem Ready.next (h : Ready d c L) (j : Fin n) [Fintype I] :
    Ready d (fun i => move j d (c i)) (peel j L).2.1 :=
  fun i => (h i).move j

theorem Ready.test_eq (h : Ready d c L) (j : Fin n) (i : I) :
    test j (peek n d c i) = test j (L i) := by
  rw [peek,(h i).read.1]
  cases L i <;> rfl

variable [Fintype I]

def traffic (n : ℕ) (d : Bank) (c : I → Option (Word A)) :=
  ∑ i, (readWord n d (c i)).2.2

theorem Ready.traffic_eq (h : Ready d c L) :
    traffic n d c = Fintype.card I * inputCost A (bits n) := by
  have hc (i : I) := (h i).read.2
  simp only [traffic,hc,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]

theorem Ready.heads_eq [LinearOrder I] (h : Ready d c L) :
    heads (peek n d c) = heads L := by
  have he (i : I) := (h i).read.1
  simp only [heads,peek,he,Option.head?_toList]

theorem Ready.peel_eq (h : Ready d c L) (j : Fin n) :
    (peel j (peek n d c)).1 = (peel j L).1 ∧
    (peel j (peek n d c)).2.2 = (peel j L).2.2 := by
  simp only [peel,h.test_eq j,true_and]

end DyadicRank.StoredHead
