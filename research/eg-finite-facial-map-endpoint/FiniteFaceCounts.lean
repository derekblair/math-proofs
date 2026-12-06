import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace EGCellCounts

variable {V I : Type*}

def pairs (r : List V) : List (V × V) := r.zip (r.drop 1 ++ r.take 1)

theorem pairs_length (r : List V) : (pairs r).length = r.length := by
  simp only [pairs,List.length_zip,List.length_append,List.length_drop,List.length_take]
  omega

abbrev Slot (r : I → List V) := Σ i, Fin (r i).length

def slotPair (r : I → List V) (s : Slot r) : V × V :=
  (pairs (r s.1))[s.2.val]'(by rw [pairs_length]; exact s.2.isLt)

theorem slotPair_optional (r : I → List V) (s : Slot r) :
    (pairs (r s.1))[s.2.val]? = some (slotPair r s) := by
  rw [List.getElem?_eq_getElem (by rw [pairs_length]; exact s.2.isLt)]
  rfl

def slotEdge (G : SimpleGraph V) (r : I → List V)
    (adj : ∀ i a b, (a,b) ∈ pairs (r i) → G.Adj a b)
    (s : Slot r) : G.edgeSet :=
  ⟨Sym2.mk (slotPair r s), by
    cases h : slotPair r s with
    | mk a b => exact adj _ a b (List.mem_of_getElem? ((slotPair_optional r s).trans (congrArg some h)))⟩

theorem incidence_count [Fintype V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : I → List V) (adj : ∀ i a b, (a,b) ∈ pairs (r i) → G.Adj a b)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s = e} = 2) :
    (∑ i : I, (r i).length) = 2 * G.edgeFinset.card := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (slotEdge G r adj))
  rw [Fintype.card_sigma, Fintype.card_sigma] at h
  simp only [two, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h, SimpleGraph.edgeFinset_card]
  exact Nat.mul_comm _ _

def eulerCharacteristic [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_r : I → List V) : Int :=
  (Fintype.card V : Int) - (G.edgeFinset.card : Int) + Fintype.card I

theorem cubic_identities [Fintype V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : I → List V) (adj : ∀ i a b, (a,b) ∈ pairs (r i) → G.Adj a b)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s = e} = 2)
    (cubic : ∀ v, G.degree v = 3) :
    (∑ i : I, ((r i).length : Int)) = 3*(Fintype.card V : Int) ∧
    2*(Fintype.card I : Int) = (Fintype.card V : Int) + 2*eulerCharacteristic G r := by
  classical
  have hd := G.sum_degrees_eq_twice_card_edges
  simp only [cubic, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
  have hdl : (Fintype.card V : Int)*3 = 2*(G.edgeFinset.card : Int) := by exact_mod_cast hd
  have hi : (∑ i : I, ((r i).length : Int)) = 2*(G.edgeFinset.card : Int) := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using
      (congrArg (fun x : Nat => (x : Int)) (incidence_count G r adj two))
  unfold eulerCharacteristic
  constructor <;> omega

theorem other_of_two {S E : Type*} [Fintype S] [DecidableEq E] (f : S → E)
    (two : ∀ e, Fintype.card {t // f t=e} = 2)
    (s : S) :
    ∃ t, (t ≠ s ∧ f s=f t) ∧ ∀ q, (q≠s ∧ f s=f q) → q=t := by
  classical
  have h := two (f s)
  rw [Fintype.card_subtype] at h
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
  have mem (x : S) : f x=f s ↔ x=a ∨ x=b := by
    have hh : x∈Finset.univ.filter (fun t => f t=f s) ↔ f x=f s := by simp
    rw [he] at hh
    simpa using hh.symm
  rcases (mem s).mp rfl with rfl | rfl
  · exact ⟨b,⟨Ne.symm hab,((mem b).mpr (.inr rfl)).symm⟩,
      fun q hq => ((mem q).mp hq.2.symm).resolve_left hq.1⟩
  · exact ⟨a,⟨hab,((mem a).mpr (.inl rfl)).symm⟩,
      fun q hq => ((mem q).mp hq.2.symm).resolve_right hq.1⟩

#print axioms other_of_two
#print axioms slotEdge
#print axioms incidence_count
#print axioms cubic_identities
end EGCellCounts
