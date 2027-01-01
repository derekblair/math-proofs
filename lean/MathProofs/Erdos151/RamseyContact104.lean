import MathProofs.Erdos151.RamseyShortDual

/-! The upper end of the standalone contact test. Count the degrees
of the five centers, the seven neighbors of the root and the remaining
twenty-two vertices separately. No assumption on an ambient layer is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Contact104
open Frozen

abbrev V := Fin 34
variable {A : SimpleGraph V} {B : Finset V} {z : V}

/-- At 135 edges there is exactly one more seven. Its position determines
the size of the cut and the degree sum on the five centers. -/
def Top (A : SimpleGraph V) (B : Finset V) (z : V) : Prop :=
  ∃ w ≠ z, (neighborsIn A univ w).card = 7 ∧
    (∀ x, x ≠ z → x ≠ w → (neighborsIn A univ x).card = 8) ∧
    ((A.Adj z w ∧ mass A (dual A univ z) = 160 ∧ links A B univ = 39) ∨
      (¬ A.Adj z w ∧ mass A (dual A univ z) = 158 ∧
        ((w ∈ B ∧ links A B univ = 38) ∨ (w ∉ B ∧ links A B univ = 39))))

theorem top (h : Thin A univ 8) (ind : Independent A B) (five : B.card = 5)
    (root : z ∈ B) (seven : (neighborsIn A univ z).card = 7) (m : mass A univ = 270) :
    Top A B z := by
  let S := univ.erase z
  have n : S.card = 33 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have total : (neighborsIn A univ z).card + links A S univ = mass A univ :=
    add_sum_erase univ (fun x => (neighborsIn A univ x).card) (mem_univ z)
  obtain ⟨w,i,small⟩ : ∃ w ∈ S, (neighborsIn A univ w).card < 8 := by
    by_contra! big
    have t := sum_le_sum big
    rw [sum_const,smul_eq_mul,n] at t
    unfold links at total
    omega
  have ne := (mem_erase.mp i).1
  have e : (neighborsIn A univ w).card + links A (S.erase w) univ = links A S univ :=
    add_sum_erase S (fun x => (neighborsIn A univ x).card) i
  have cap (x) (_ : x ∈ S.erase w) := h.deg (mem_univ x)
  have t := sum_le_sum cap
  rw [sum_const,smul_eq_mul,card_erase_of_mem i,n] at t
  change links A (S.erase w) univ ≤ _ at t
  have d : (neighborsIn A univ w).card = 7 := by omega
  have other (x) (a : x ≠ z) (b : x ≠ w) : (neighborsIn A univ x).card = 8 := by
    have j : x ∈ S.erase w := mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ _⟩⟩
    by_contra diff
    have u := sum_lt_sum cap ⟨x,j,lt_of_le_of_ne (cap x j) diff⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem i,n] at u
    change links A (S.erase w) univ < _ at u
    omega
  have count (T : Finset V) (out : z ∉ T) :
      links A T univ + (if w ∈ T then 1 else 0) = T.card * 8 := by
    have each (x) (j : x ∈ T) :
        (neighborsIn A univ x).card + (if x = w then 1 else 0) = 8 := by
      by_cases eq : x = w
      · subst x
        rw [ite_eq_left rfl,d]
      rw [ite_eq_right eq,other x (fun a => out (a ▸ j)) eq,add_zero]
    have u := sum_congr (s₁ := T) rfl each
    rw [sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul] at u
    exact u
  refine ⟨w,ne,d,other,?_⟩
  have around := count (neighborsIn A univ z) (fun j => (mem_neighbors.mp j).2.ne rfl)
  change rowsum A univ z + _ = _ at around
  simp only [mem_neighbors,mem_univ,true_and,seven] at around
  have split := h.mass_split (mem_univ z)
  have centers := count (B.erase z) (notMem_erase _ _)
  rw [card_erase_of_mem root,five] at centers
  simp only [mem_erase,and_iff_right ne] at centers
  have sumB : (neighborsIn A univ z).card + links A (B.erase z) univ = links A B univ :=
    add_sum_erase B (fun x => (neighborsIn A univ x).card) root
  by_cases adj : A.Adj z w
  · have miss : w ∉ B := fun j => ind root j adj
    rw [ite_eq_right miss] at centers
    rw [ite_eq_left adj] at around
    exact .inl ⟨adj,by omega,by omega⟩
  rw [ite_eq_right adj] at around
  refine .inr ⟨adj,by omega,?_⟩
  by_cases j : w ∈ B
  · rw [ite_eq_left j] at centers
    exact .inl ⟨j,by omega⟩
  rw [ite_eq_right j] at centers
  exact .inr ⟨j,by omega⟩

/-- Both bounds on the surviving mass apply at every budget. -/
structure Budget (A : SimpleGraph V) (B : Finset V) (z : V) : Prop where
  centers : links A B univ = 38 ∨ links A B univ = 39
  privateCount : 58 ≤ links A B univ + 16 + (pocket A B z).card
  lower : mass A univ ≤ mass A (dual A univ z) + 112
  upper : mass A univ + mass A (dual A univ z) ≤ 2 * links A B univ + 352
  ceiling : mass A univ ≤ 270
  last : mass A univ = 270 → Top A B z

theorem budget (h : Thin A univ 8) (ind : Independent A B) (five : B.card = 5)
    (root : z ∈ B) (seven : (neighborsIn A univ z).card = 7)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) : Budget A B z := by
  have four : (B.erase z).card = 4 := by rw [card_erase_of_mem root,five]
  have sumB : (neighborsIn A univ z).card + links A (B.erase z) univ = links A B univ :=
    add_sum_erase B (fun x => (neighborsIn A univ x).card) root
  have high := sum_le_sum (s := B.erase z) fun y _ => h.deg (mem_univ y)
  rw [sum_const,smul_eq_mul,four] at high
  change links A (B.erase z) univ ≤ _ at high
  have low := pocket_lower five cross
  rw [← add_sum_erase B _ root] at low
  have small := sum_le_sum (s := B.erase z) fun y i =>
    pocket_upper h ind five (mem_erase.mp i).2
  rw [sum_const,smul_eq_mul,four] at small
  have := pocket_upper h ind five root
  let U := neighborsIn A univ z
  have sep : Disjoint B U :=
    disjoint_left.mpr fun _ i j => ind root i (mem_neighbors.mp j).2
  have bound := sum_le_sum (s := U) fun x _ => h.deg (mem_univ x)
  rw [sum_const,smul_eq_mul,show U.card = 7 from seven] at bound
  change rowsum A univ z ≤ _ at bound
  let T := univ \ (B ∪ U)
  have n : T.card = 22 := by
    unfold T U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint sep,five,seven]
  have cap := sum_le_sum (s := T) fun x _ => h.deg (mem_univ x)
  rw [sum_const,smul_eq_mul,n] at cap
  change links A T univ ≤ _ at cap
  have total : links A T univ + links A (B ∪ U) univ = mass A univ :=
    sum_sdiff (f := fun x => (neighborsIn A univ x).card) (subset_univ (B ∪ U))
  rw [links_add sep] at total
  change links A T univ + (links A B univ + rowsum A univ z) = mass A univ at total
  have split := h.mass_split (mem_univ z)
  obtain ⟨_,even⟩ := mass_even A univ
  exact ⟨by omega,by omega,by omega,by omega,by omega,top h ind five root seven⟩

/-- Count all noncenters with a given number of contacts, including
neighbors of the root that disappear in its deletion. -/
def hits (A : SimpleGraph V) (B : Finset V) (k : ℕ) :=
  ((univ \ B).filter fun x => (neighborsIn A B x).card = k).card

def Profiles (A : SimpleGraph V) (B : Finset V) : Prop :=
  (∀ x ∉ B, (neighborsIn A B x).card ≤ 3) ∧
    ((links A B univ = 38 ∧ hits A B 1 = 20 ∧ hits A B 2 = 9 ∧ hits A B 3 = 0) ∨
     (links A B univ = 39 ∧ hits A B 1 = 19 ∧ hits A B 2 = 10 ∧ hits A B 3 = 0) ∨
     (links A B univ = 39 ∧ hits A B 1 = 20 ∧ hits A B 2 = 8 ∧ hits A B 3 = 1))

/-- After charging two contacts per noncenter and crediting the private
vertices, at most one unit remains. -/
theorem Budget.profiles (b : Budget A B z) (h : Thin A univ 8) (ind : Independent A B)
    (five : B.card = 5) (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) :
    Profiles A B := by
  let T := univ \ B
  let d := fun x => (neighborsIn A B x).card
  have n : T.card = 29 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,five]
  have pos (x) (i : x ∈ T) : 1 ≤ d x := card_pos.mpr (cross x (mem_sdiff.mp i).2)
  have sub : T.filter (fun x => d x = 1) ⊆ B.biUnion (pocket A B) := by
    intro x i
    obtain ⟨j,one⟩ := mem_filter.mp i
    obtain ⟨y,e⟩ := card_eq_one.mp one
    have m : y ∈ B := singleton_subset_iff.mp (e.symm.subset.trans (filter_subset _ _))
    exact mem_biUnion.mpr ⟨y,m,mem_filter.mpr ⟨j,e⟩⟩
  have priv := (card_le_card sub).trans
    (card_biUnion_le_card_mul B (pocket A B) 4 (fun _ i => pocket_upper h ind five i))
  rw [five] at priv
  change hits A B 1 ≤ _ at priv
  have total : (∑ x ∈ T, d x) = links A B univ := by
    have eq := links_add (G := A) (U := B) (show Disjoint T B from sdiff_disjoint)
    rw [show T ∪ B = univ from sdiff_union_of_subset (subset_univ _),
      links_flip A univ B,links_independent ind,add_zero] at eq
    exact eq.symm
  have point (x) (i : x ∈ T) :
      d x + (if d x = 1 then 1 else 0) = 2 + (d x - 2) := by
    have := pos x i
    split <;> omega
  have charge := sum_congr (s₁ := T) rfl point
  rw [sum_add_distrib,sum_add_distrib,total,← card_filter,sum_const,smul_eq_mul,n] at charge
  change links A B univ + hits A B 1 = 29 * 2 + ∑ x ∈ T, (d x - 2) at charge
  have := b.centers
  have cap (x) (i : x ∈ T) : d x ≤ 3 := by
    have := single_le_sum (f := fun y => d y - 2) (fun _ _ => Nat.zero_le _) i
    omega
  have triples (x) (i : x ∈ T) : d x - 2 = (if d x = 3 then 1 else 0) := by
    have := cap x i
    split <;> omega
  have all (x) (i : x ∈ T) :
      (if d x = 1 then 1 else 0) + (if d x = 2 then 1 else 0) +
        (if d x = 3 then 1 else 0) = 1 := by
    have := cap x i
    have := pos x i
    split_ifs <;> omega
  rw [sum_congr (s₁ := T) rfl triples,← card_filter] at charge
  change links A B univ + hits A B 1 = 29 * 2 + hits A B 3 at charge
  have count := sum_congr (s₁ := T) rfl all
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,← card_filter,
    sum_const,smul_eq_mul,n] at count
  change hits A B 1 + hits A B 2 + hits A B 3 = 29 * 1 at count
  exact ⟨fun x i => cap x (mem_sdiff.mpr ⟨mem_univ _,i⟩),by omega⟩

end Erdos151.Contact104
