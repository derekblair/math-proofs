import MathProofs.Erdos151.RamseyPocket91Last

/-! A degree-six member of any independent seven among the outsiders
forces a twenty-fourth contact. In the special cut the six pair
vertices therefore supply at least eighteen contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen Frozen.PocketSum

variable {A : SimpleGraph (Fin 34)} {B I : Finset (Fin 34)} {z x : Fin 34}

theorem Frozen.PairShape.outside_degree (p : PairShape A B z) (m : x ∈ others A B z) :
    (neighborsIn A (others A B z) x).card ≤ 6 := by
  have sub : B.erase z ⊆ dual A univ z := fun _ i =>
    mem_dual.mpr ⟨mem_univ _,(mem_erase.mp i).1,p.ind p.root (mem_erase.mp i).2⟩
  have eq : others A B z ∪ B.erase z = dual A univ z := sdiff_union_of_subset sub
  have split := links_split (G := A) (U := {x})
    (show Disjoint (others A B z) (B.erase z) from sdiff_disjoint)
  simp only [eq,links,sum_singleton] at split
  have hi := (p.thin.away (mem_univ z)).deg (show x ∈ dual A univ z from (mem_sdiff.mp m).1)
  by_cases i : x ∈ pairVertices A B z
  · rw [centers_only m,p.two x i] at split
    omega
  have := one_center (show x ∈ privatePart A B z from mem_sdiff.mpr ⟨m,i⟩)
  omega

def OutsideSevens (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop :=
  ∀ I ⊆ others A B z, Independent A I → I.card = 7 →
    let D := others A B z \ I
    24 ≤ links A D I ∨ ∀ x ∈ I, (neighborsIn A D x).card ≤ 5

theorem Frozen.PairShape.outside_sevens (p : PairShape A B z) : OutsideSevens A B z := by
  intro I sub free n
  let D := others A B z \ I
  have size : D.card = 15 := by unfold D; rw [card_sdiff_of_subset sub,p.centers.1,n]
  have sep : Disjoint D I := sdiff_disjoint
  have part : D ∪ I = others A B z := sdiff_union_of_subset sub
  have inc : D ∪ I ⊆ dual A univ z := by rw [part]; exact sdiff_subset
  have thin := (p.thin.away (mem_univ z)).restrict inc
  have low := thin.into_maximum n free sep
  change 2 * D.card ≤ links A D I + 7 at low
  have room (x) (m : x ∈ others A B z) :
      (neighborsIn A D x).card + (neighborsIn A I x).card ≤ 6 := by
    have split := links_split (G := A) (U := {x}) sep
    simp only [part,links,sum_singleton] at split
    rw [← split]
    exact p.outside_degree m
  by_cases high : 24 ≤ links A D I
  · exact .inl high
  have tight : Pocket91.Tight A D I :=
    ⟨thin,sep,free,size,n,fun x i => room x (mem_sdiff.mp i).1,by omega⟩
  refine .inr (fun x i => ?_)
  have := room x (sub i)
  have no : (neighborsIn A D x).card ≠ 6 := tight.not_six i
  change (neighborsIn A D x).card ≤ 5
  omega

theorem Frozen.PairShape.eighteen (p : PairShape A B z) (s : I ⊆ others A B z)
    (free : Independent A I) (n : I.card = 7) (pairs : pairVertices A B z ⊆ I)
    (need : 23 ≤ links A (others A B z \ I) I) :
    18 ≤ links A (pairVertices A B z) (others A B z \ I) := by
  let D := others A B z \ I
  have one : (I \ pairVertices A B z).card = 1 := by
    rw [card_sdiff_of_subset pairs,n,p.count]
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have mem : x ∈ I \ pairVertices A B z := by rw [eq]; exact mem_singleton_self _
  have i := (mem_sdiff.mp mem).1
  have bound : (neighborsIn A D x).card ≤ 6 :=
    (card_le_card (filter_subset_filter _ (show D ⊆ others A B z from sdiff_subset))).trans
      (p.outside_degree (s i))
  have a := links_add (G := A) (U := D)
    (show Disjoint (I \ pairVertices A B z) (pairVertices A B z) from sdiff_disjoint)
  rw [sdiff_union_of_subset pairs,eq,links_flip A I D] at a
  have bnd : links A {x} D = (neighborsIn A D x).card := by rw [links,sum_singleton]
  change 23 ≤ links A D I at need
  change 18 ≤ links A (pairVertices A B z) D
  rcases p.outside_sevens I s free n with high|small
  · change 24 ≤ links A D I at high
    omega
  have low : (neighborsIn A D x).card ≤ 5 := small x i
  omega

def PocketContactTest (m : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z → m ≤ mass G univ → PocketBudget G B z → OrderedGaps G B z →
    OutsideSevens G B z →
    (∀ K ⊆ B.erase z, K.card = 3 → 48 ≤ mass G (K.biUnion (pocket G B)) +
      4*links G (pairsWithin G B z K) (K.biUnion (pocket G B))) →
    (mass G (dual G univ z) ≤ 158 ∨
      (mass G (dual G univ z) = 160 ∧ ∃ I ⊆ others G B z,
        Independent G I ∧ I.card = 7 ∧ pairVertices G B z ⊆ I ∧
        let D := others G B z \ I
        D.card = 15 ∧ 23 ≤ links G D I ∧ mass G D ≤ 58 ∧ 18 ≤ links G (pairVertices G B z) D)) →
    False

theorem PocketContactTest.reduce {m : ℕ} (test : PocketContactTest m)
    (floor : ∀ A : SimpleGraph (Fin 34), Thin A univ 8 → m ≤ mass A univ) : PocketSumTest := by
  intro G B z p _ budget order gaps small
  apply test p (floor G p.thin) budget order p.outside_sevens gaps
  rcases small with low|⟨e,I,s,free,n,pairs,size,need,cap,_⟩
  · exact .inl low
  exact .inr ⟨e,I,s,free,n,pairs,size,need,cap,p.eighteen s free n pairs need⟩

end Erdos151
