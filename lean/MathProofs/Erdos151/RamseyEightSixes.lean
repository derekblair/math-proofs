import MathProofs.Erdos151.RamseySixSeven

/-! At equality in the rounded count, each six and each seven sees
at least two sixes. The four sevens take at least eight of the 24
contacts from sixes to low vertices. Thus each six sees exactly two
sixes, and erasing one six leaves six edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem six_contacts (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) (eight : (sixes A).card = 8) :
    mass A (sixes A) = 16 ∧
      (∀ x ∈ sixes A, (neighborsIn A (sixes A) x).card = 2) ∧
      ∀ x, (neighborsIn A univ x).card ≤ 7 → 2 ≤ (neighborsIn A (sixes A) x).card := by
  have low (x : Point) (u : (neighborsIn A univ x).card ≤ 7) :
      2 ≤ (neighborsIn A (sixes A) x).card := by
    have := six_seven_row h m lo x
    have := lo x
    have eq := rounded_exact h m lo eight x
    unfold needed at eq
    split_ifs at eq <;> omega
  have num : (sevens A).card = 4 := by have := degree_counts h m lo; omega
  have to_seven := sum_le_sum (s := sevens A) fun x i => low x (mem_sevens.mp i).le
  rw [sum_const,smul_eq_mul,num,incidence_flip] at to_seven
  have each (x) (i : x ∈ sixes A) :
      (neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card = 3 := by
    rw [rounded_exact h m lo eight,mem_sixes.mp i] <;> rfl
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul,eight] at total
  have two (x) (i : x ∈ sixes A) := low x (mem_sixes.mp i).le
  have lower := sum_le_sum two
  rw [sum_const,smul_eq_mul,eight] at lower
  refine ⟨by unfold mass; omega,?_,low⟩
  intro x i
  by_contra ne
  have strict := sum_lt_sum two ⟨x,i,lt_of_le_of_ne (two x i) ne.symm⟩
  rw [sum_const,smul_eq_mul,eight] at strict
  omega

theorem eight_sixes (h : Rows A L) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) (eight : (sixes A).card = 8)
    (sub : triples L ⊆ sixes A) (size : (triples L).card = 7) :
    mass A (triples L) = 12 ∧ ∀ x, (L x).card = 2 → 1 ≤ (neighborsIn A (triples L) x).card := by
  obtain ⟨count,two,low⟩ := six_contacts h.thin m lo eight
  obtain ⟨v,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (triples L).card < (sixes A).card by omega)
  have erased : triples L = (sixes A).erase v := by
    apply eq_of_subset_of_card_le
    · intro y j
      exact mem_erase.mpr ⟨fun e => out (e ▸ j),sub j⟩
    rw [card_erase_of_mem i,eight,size] <;> omega
  rw [erased]
  have at_v := mass_erase A i
  have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
      (sixes A) v = (sixes A).erase v := by ext; simp only [mem_erase]
  rw [same,two v i,count] at at_v
  refine ⟨by omega,?_⟩
  intro x d
  have := h.degree x
  have := low x (by omega)
  have inside : (neighborsIn A (sixes A) x).erase v ⊆ neighborsIn A ((sixes A).erase v) x := by
    intro y j
    obtain ⟨ne,k⟩ := mem_erase.mp j
    obtain ⟨u,e⟩ := mem_neighbors.mp k
    exact mem_neighbors.mpr ⟨mem_erase.mpr ⟨ne,u⟩,e⟩
  have keep := card_le_card inside
  by_cases hit : v ∈ neighborsIn A (sixes A) x
  · rw [card_erase_of_mem hit] at keep
    omega
  rw [erase_eq_of_notMem hit] at keep
  omega

end Erdos151.MarkSums.TripleBlocks
