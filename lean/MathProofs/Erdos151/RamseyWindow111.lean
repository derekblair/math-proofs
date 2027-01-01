import MathProofs.Erdos151.RamseyQuiet111
import MathProofs.Erdos151.RamseyTie111

/-! Unmarked 26/77 test. Index the seven rows by N. The two
six-entry rows are indexed by D and the low columns form L. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104 Window94

variable {A : SimpleGraph V} {x : V}

structure Extension (A : SimpleGraph V) (S N D L : Finset V) : Prop where
  core : Thin A S 7
  size : S.card = 26
  edges : mass A S = 154
  dis : Disjoint S N
  rows : N.card = 7
  free : Independent A N
  small : D ⊆ N
  two : D.card = 2
  inside : L ⊆ S
  length : ∀ y ∈ N, (neighborsIn A S y).card + (if y ∈ D then 1 else 0) = 7
  unique : ∀ y ∈ N, (neighborsIn A L y).card = 1
  column : ∀ y ∈ S, (neighborsIn A S y).card + (neighborsIn A N y).card +
    (if y ∈ L then 1 else 0) = 8
  cover : ∀ y ∈ S, 2 ≤ (neighborsIn A L y).card + (neighborsIn A D y).card
  cap : Thin A (S ∪ N) 8

set_option maxHeartbeats 1000000 in
theorem extend (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x) (i : x ∈ quiet A) :
    let S := dual A univ x
    let N := neighborsIn A univ x
    Extension A S N (N ∩ lowSet A) (S ∩ lowSet A) := by
  intro S N
  obtain ⟨seven,n,e,two,allY⟩ := cut h m d i
  have short : N ∩ lowSet A = neighborsIn A (lowSet A) x := by
    ext y
    simp [N,mem_neighbors,and_comm]
  refine ⟨h.away (mem_univ _),n,e,?_,seven,neighbors_independent h.tf (mem_univ _),
    inter_subset_left,by rw [short]; exact two,inter_subset_left,?_,?_,?_,?_,h.restrict (subset_univ _)⟩
  · exact disjoint_left.mpr fun y a b => (mem_dual.mp a).2.2 (mem_neighbors.mp b).2
  · intro y j
    have row : (neighborsIn A S y).card + 1 = deg A y := h.row_size (mem_univ x) j
    have iff : y ∈ N ∩ lowSet A ↔ deg A y = 7 := by simp [j,lowSet]
    have hi : deg A y ≤ 8 := h.deg (mem_univ y)
    have := d y
    simp only [iff]
    split <;> omega
  · intro y j
    have adj := (mem_neighbors.mp j).2
    have eq : neighborsIn A (S ∩ lowSet A) y = (neighborsIn A (lowSet A) y).erase x := by
      ext z
      simp only [S,mem_neighbors,mem_inter,mem_erase,mem_dual,mem_univ,true_and]
      have no : A.Adj y z → ¬ A.Adj x z := fun f g =>
        h.tf (mem_univ x) (mem_univ y) (mem_univ z) adj g f
      exact ⟨fun ⟨⟨⟨ne,_⟩,k⟩,f⟩ => ⟨ne,k,f⟩, fun ⟨ne,k,f⟩ => ⟨⟨⟨ne,no f⟩,k⟩,f⟩⟩
    have z : x ∈ neighborsIn A (lowSet A) y :=
      mem_neighbors.mpr ⟨(mem_filter.mp i).1,adj.symm⟩
    rw [eq,card_erase_of_mem z,allY y j]
  · intro y j
    have split : (neighborsIn A S y).card + (neighborsIn A N y).card = deg A y :=
      degree_split (G := A) (S := univ) (v := x) j
    have iff : y ∈ S ∩ lowSet A ↔ deg A y = 7 := by simp [j,lowSet]
    have hi : deg A y ≤ 8 := h.deg (mem_univ y)
    have := d y
    simp only [iff]
    split <;> omega
  intro y j
  have incl : neighborsIn A (lowSet A) y ⊆
      neighborsIn A (S ∩ lowSet A) y ∪ neighborsIn A (N ∩ lowSet A) y := by
    intro z k
    obtain ⟨a,b⟩ := mem_neighbors.mp k
    by_cases f : A.Adj x z
    · exact mem_union.mpr (.inr (mem_neighbors.mpr
        ⟨mem_inter.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,f⟩,a⟩,b⟩))
    have ne : z ≠ x := by
      rintro rfl
      exact (mem_dual.mp j).2.2 b.symm
    exact mem_union.mpr (.inl (mem_neighbors.mpr
      ⟨mem_inter.mpr ⟨mem_dual.mpr ⟨mem_univ _,ne,f⟩,a⟩,b⟩))
  have size := card_le_card incl
  rw [hits h d] at size
  exact (need y).trans (size.trans (card_union_le _ _))

def early : List (ℕ × ℕ) :=
  [(7,30),(7,31),(6,37),(4,51),(5,44),(7,32),(6,38),(5,45)]

def later : List (ℕ × ℕ) :=
  [(6,39),(6,40),(6,41),(5,46),(5,47)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem allMinima {S : Finset V} (h : Thin A S 7) (n : S.card = 26) (m : mass A S = 154) :
    Minimum A S 10 ((7,33) :: (early ++ later)) := by
  refine Window94.choose (a := 10) (n := 26) (k := 6) (e := 77) (b := 95) (f := raised)
    h n m (by decide) (by decide) ?_ (by decide +kernel)
  intro T t
  unfold raised
  split
  next i => exact tight_six_floors.1 t i
  split
  next i => exact tight_six_floors.2.1 t i
  split
  next i => exact tight_six_floors.2.2 t i
  exact (edge_bounds 6 (by decide) t).2

private theorem tied {d c : ℕ} (hi : d ≤ 7) (ne : d ≠ 7)
    (row : 154 ≤ 2*c + 2*(d*7)) (eq : 94 + 10*d = 2*c + 2*(d*d)) :
    (d,c) ∈ early ++ later := by
  have a : (d = 4 ∧ c = 51) ∨ (d = 5 ∧ c = 47) ∨ (d = 6 ∧ c = 41) := by
    interval_cases d <;> omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

/-- If the first minimum found is 18/33, change to a different
minimizer. This needs no cover of the 18/33 cores. -/
theorem window {S : Finset V} (h : Thin A S 7) (n : S.card = 26) (m : mass A S = 154) :
    Minimum A S 10 (early ++ later) := by
  obtain ⟨x,i,c,b,e,least⟩ := allMinima h n m
  rcases List.mem_cons.mp b with a|a
  · simp only [Prod.mk.injEq] at a
    obtain ⟨d,rfl⟩ := a
    have base : score A S x = 164 := by rw [score,e,d]
    have low (y) (j : y ∈ S) : 94 + 10*(neighborsIn A S y).card ≤ score A S y := by
      have t := least y j
      rw [base,d] at t
      omega
    obtain ⟨y,j,hit,ne⟩ := nonseven h n m low
    obtain ⟨k,f⟩ := mass_even A (dual A S y)
    refine ⟨y,j,k,?_,f,?_⟩
    · have := h.rowsum_le y
      have := h.mass_split j
      rw [score,f] at hit
      exact tied (h.deg j) ne (by omega) hit
    intro w l
    have := low w l
    omega
  exact ⟨x,i,c,a,e,least⟩

def Exclude (batch : List (ℕ × ℕ)) : Prop :=
  ∀ {A : SimpleGraph V} {S N D L : Finset V}, Extension A S N D L → ¬ Minimum A S 10 batch

theorem impossible (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x)
    (left : Exclude early) (right : Exclude later) : False := by
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (quiet A).card by have := many h m d need; omega)
  have extn := extend h m d need i
  dsimp only at extn
  obtain ⟨y,j,c,b,eq,least⟩ := window extn.core extn.size extn.edges
  rcases List.mem_append.mp b with a|a
  · exact left extn ⟨y,j,c,a,eq,least⟩
  exact right extn ⟨y,j,c,a,eq,least⟩

end Erdos151.Quiet111
