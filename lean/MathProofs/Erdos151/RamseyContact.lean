import MathProofs.Erdos151.RamseyInventory

/-! The empty vertices have to see each mark. Count one entire row
and the private groups at the other five marks. When a group of
three misses an empty vertex, add that vertex to the group before
applying the maximum independent set inequality. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {a : Fin 6}

def Frozen.CoversBlanks (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) :=
  ∀ a, ∀ x ∈ blank L, (neighborsIn A (row L a) x).Nonempty

theorem Frozen.covers_blanks {X : Fin 34 → Finset (Fin 34)}
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    CoversBlanks (residual_of_layer ok).graph L := by
  intro i x m
  have no : i ∉ L x := by rw [card_eq_zero.mp (mem_filter.mp m).2]; simp
  obtain ⟨y,t,u⟩ := (conditions ok).2.2.2.1 x i no
  exact ⟨y,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,t⟩⟩

theorem Frozen.Rows.full_contacts (h : Rows A L) (four : (group L a).card = 4) :
    2 * (blank L).card ≤ links A (blank L) (group L a) + 4 :=
  (h.private_part a).1.into_maximum four (h.private_part a).2 (blank_disjoint _ _)

theorem Frozen.Rows.missing_degree (h : Rows A L) (three : (group L a).card = 3)
    {x} (m : x ∈ blank L) (u : (neighborsIn A (group L a) x).card < 1) :
    2 * (blank L).card ≤ links A (blank L) (group L a) +
      (neighborsIn A (blank L) x).card + 6 := by
  obtain ⟨small,i⟩ := h.private_part a
  have b := blank_disjoint L a
  have out := disjoint_left.mp b m
  have ind : Independent A (insert x (group L a)) := i.insert_with (by
    intro y t e
    exact (not_le.mpr u) (card_pos.mpr ⟨y,mem_neighbors.mpr ⟨t,e⟩⟩))
  have d : Disjoint ((blank L).erase x) (insert x (group L a)) := by
    apply disjoint_left.mpr
    intro y t v
    obtain ⟨ne,m'⟩ := mem_erase.mp t
    exact disjoint_left.mp b m' ((mem_insert.mp v).resolve_left ne)
  have sub : (blank L).erase x ∪ insert x (group L a) ⊆ blank L ∪ group L a :=
    union_subset ((erase_subset _ _).trans subset_union_left)
      (insert_subset (mem_union_left _ m) subset_union_right)
  have t := (small.restrict sub).into_maximum
    (by rw [card_insert_of_notMem out,three]) ind d
  have l := links_mono (G := A) (U := insert x (group L a)) (erase_subset x (blank L))
  have add : links A (blank L) (insert x (group L a)) =
      (neighborsIn A (blank L) x).card + links A (blank L) (group L a) := by
    rw [links_flip,links_flip A (blank L) (group L a),links,sum_insert out]
    rfl
  rw [add] at l
  rw [card_erase_of_mem m] at t
  unfold links at *
  omega

theorem Frozen.Rows.three_contacts (h : Rows A L) (three : (group L a).card = 3) :
    (blank L).card ≤ links A (blank L) (group L a) ∨
    ∃ x ∈ blank L, 2 * (blank L).card ≤ links A (blank L) (group L a) +
      (neighborsIn A (blank L) x).card + 6 := by
  by_cases all : ∀ x ∈ blank L, 1 ≤ (neighborsIn A (group L a) x).card
  · left
    simpa only [links,sum_const,smul_eq_mul,mul_one] using sum_le_sum all
  push Not at all
  obtain ⟨x,m,u⟩ := all
  exact .inr ⟨x,m,h.missing_degree three m u⟩

def Frozen.offRow (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :=
  (twice L).filter fun x => a ∉ L x

theorem Frozen.Rows.row_budget_on (h : Rows A L) (a : Fin 6) (D : Finset (Fin 34)) :
    links A D (blank L) + links A D (row L a) +
      (∑ b ∈ univ.erase a, links A D (group L b)) +
      links A (offRow L a) D ≤ D.card * 8 := by
  have d : Disjoint (blank L) (row L a) := by
    apply disjoint_left.mpr
    intro x u v
    have k := card_pos.mpr (show (L x).Nonempty from ⟨a,(mem_filter.mp v).2⟩)
    have := (mem_filter.mp u).2
    omega
  have p : Disjoint (blank L ∪ row L a) ((univ.erase a).biUnion (group L)) := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨b,t,r⟩ := mem_biUnion.mp v
    rcases mem_union.mp u with m|m
    · exact disjoint_left.mp (blank_disjoint L b) m r
    · have am := (mem_filter.mp m).2
      rw [(mem_filter.mp r).2,mem_singleton] at am
      exact (mem_erase.mp t).1 am.symm
  have dis : Disjoint (blank L ∪ row L a ∪ (univ.erase a).biUnion (group L)) (offRow L a) := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨two,no⟩ := mem_filter.mp v
    have n := (mem_filter.mp two).2
    rcases mem_union.mp u with m|m
    · rcases mem_union.mp m with t|t
      · have := (mem_filter.mp t).2
        omega
      exact no (mem_filter.mp t).2
    obtain ⟨b,_,t⟩ := mem_biUnion.mp m
    rw [(mem_filter.mp t).2,card_singleton] at n
    omega
  have y := links_mono (G := A) (U := D)
    (subset_univ (blank L ∪ row L a ∪ (univ.erase a).biUnion (group L) ∪ offRow L a))
  have part : (↑(univ.erase a) : Set (Fin 6)).PairwiseDisjoint (group L) :=
    fun _ _ _ _ ne => groups_disjoint ne
  rw [links_add dis,links_add p,links_add d,links_flip A (blank L) D,links_groups part,links_flip A (row L a),
    links_flip A univ D] at y
  have q := sum_le_sum (s := D) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at q
  simp_rw [links_flip A D (group L _)]
  exact y.trans q

theorem Frozen.Rows.row_budget (h : Rows A L) (a : Fin 6) :
    mass A (blank L) + links A (blank L) (row L a) +
      (∑ b ∈ univ.erase a, links A (blank L) (group L b)) +
      links A (offRow L a) (blank L) ≤ (blank L).card * 8 := by
  exact h.row_budget_on a (blank L)

theorem Frozen.Rows.reserved_off (h : Rows A L) (c : CoversBlanks A L) (a : Fin 6) :
    mass A (blank L) + (blank L).card +
      (∑ i ∈ univ.erase a, links A (blank L) (group L i)) +
      links A (offRow L a) (blank L) ≤ (blank L).card * 8 := by
  have t := sum_le_sum (s := blank L) fun x m =>
    (show 1 ≤ (neighborsIn A (row L a) x).card from card_pos.mpr (c a x m))
  rw [sum_const,smul_eq_mul,mul_one] at t
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left t _) _) _).trans
    (h.row_budget a)

theorem Frozen.Rows.reserved (h : Rows A L) (c : CoversBlanks A L) (a : Fin 6) :
    mass A (blank L) + (blank L).card +
      ∑ i ∈ univ.erase a, links A (blank L) (group L i) ≤ (blank L).card * 8 := by
  have := h.reserved_off c a
  omega

end Erdos151
