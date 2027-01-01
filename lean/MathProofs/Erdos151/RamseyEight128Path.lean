import MathProofs.Erdos151.RamseyEight128Pairs

/-! If every untouched double sees two of the four side vertices,
a path of length two forces a partition into two pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

variable {A : SimpleGraph Point} {B Z H I : Finset Point} {x u v : Point}

theorem shared (h : Thin A univ 8) (out : x ∉ I) (side : ∀ y ∈ H, A.Adj x y)
    (contact : ∀ z ∈ I, ∀ y ∈ H, A.Adj z y) :
    H.card = 2 → I.card + 1 ≤ (∑ y ∈ H, SixJoined.charge A y) := by
  intro two
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have sub : insert x I ⊆ label A univ a b := by
    intro z m
    rcases mem_insert.mp m with rfl|j
    · exact mem_label.mpr ⟨mem_univ _,(side a (by simp)).symm,(side b (by simp)).symm⟩
    exact mem_label.mpr ⟨mem_univ _,(contact z j a (by simp)).symm,(contact z j b (by simp)).symm⟩
  have cost := card_le_card sub
  rw [card_insert_of_notMem out] at cost
  have := LowPairs.common h ne (SixJoined.degree A a) (SixJoined.degree A b) (by omega)
  rw [sum_pair ne]
  omega

theorem side_subset (tf : TriangleFreeOn A univ) (edge : A.Adj u v) (B : Finset Point) :
    neighborsIn A B v ⊆ B \ neighborsIn A B u :=
  fun _ m => mem_sdiff.mpr ⟨(mem_neighbors.mp m).1,fun j =>
    disjoint_left.mp (apart tf edge B) j m⟩

theorem path (h : Thin A univ 8) (out : x ∉ Z) (side : ∀ y ∈ B, A.Adj x y)
    (cap : ∀ z ∈ Z, (neighborsIn A B z).card ≤ 2)
    (four : B.card = 4) (size : Z.card = 4) (dense : 6 ≤ mass A Z)
    (many : 8 ≤ links A Z B) : 5 ≤ ∑ y ∈ B, SixJoined.charge A y := by
  have full (z) (m : z ∈ Z) : (neighborsIn A B z).card = 2 := by
    by_contra no
    have total := sum_lt_sum cap ⟨z,m,lt_of_le_of_ne (cap z m) no⟩
    rw [sum_const,smul_eq_mul,size] at total
    unfold links at many
    omega
  obtain ⟨u,mu,big⟩ : ∃ u ∈ Z, 2 ≤ (neighborsIn A Z u).card := by
    by_contra! small
    have total := sum_le_sum (s := Z) fun y m =>
      show (neighborsIn A Z y).card ≤ 1 by have := small y m; omega
    rw [sum_const,smul_eq_mul,size] at total
    unfold mass at dense
    omega
  let P := neighborsIn A B u
  let I := neighborsIn A Z u
  have sub : P ⊆ B := filter_subset _ _
  have two : P.card = 2 := full u mu
  have other : (B \ P).card = 2 := by rw [card_sdiff_of_subset sub,four,two]
  have same (v) (m : v ∈ I) : neighborsIn A B v = B \ P :=
    eq_of_subset_of_card_le (side_subset h.tf (mem_neighbors.mp m).2 B)
      (by rw [other,full v (mem_neighbors.mp m).1])
  have first := shared h (H := P)
    (show x ∉ ({u} : Finset Point) from fun j => out ((mem_singleton.mp j).symm ▸ mu))
    (fun y (m : y ∈ P) => side y (sub m))
    (fun z j y m => by rw [mem_singleton.mp j]; exact (mem_neighbors.mp m).2) two
  have second := shared h (H := B \ P) (show x ∉ I from fun j => out (mem_neighbors.mp j).1)
    (fun y (m : y ∈ B \ P) => side y (mem_sdiff.mp m).1)
    (fun z j y m => (mem_neighbors.mp ((same z j).symm.subset m)).2) other
  have := sum_sdiff (f := SixJoined.charge A) sub
  rw [card_singleton] at first
  change 2 ≤ I.card at big
  omega

end Erdos151.MarkSums.Eight128
