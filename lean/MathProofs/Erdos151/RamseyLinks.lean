import MathProofs.Erdos151.RamseyProfile

/-! Count incidences across a partition, with both orientations counted
inside a single part. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T U : Finset V}

def links (G : SimpleGraph V) (S T : Finset V) := ∑ x ∈ S, (neighborsIn G T x).card

theorem links_flip (G : SimpleGraph V) (S T : Finset V) : links G S T = links G T S :=
  incidence_flip G S T

theorem links_add [DecidableEq V] (d : Disjoint S T) : links G (S ∪ T) U = links G S U + links G T U :=
  sum_union d

theorem links_split [DecidableEq V] (d : Disjoint S T) : links G U (S ∪ T) = links G U S + links G U T := by
  rw [links_flip,links_add d,links_flip G S,links_flip G T]

theorem links_self (G : SimpleGraph V) (S : Finset V) : links G S S = mass G S := rfl

theorem links_mono (s : S ⊆ T) : links G S U ≤ links G T U :=
  sum_le_sum_of_subset s

theorem links_independent (i : Independent G S) : links G S S = 0 := by
  apply sum_eq_zero
  intro x u
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ t => i u (mem_neighbors.mp t).1 (mem_neighbors.mp t).2

theorem links_join [DecidableEq V] (d : Disjoint S T) :
    mass G (S ∪ T) = mass G S + mass G T + 2 * links G S T := by
  rw [← links_self,links_add d,links_split d,links_split d,links_flip G T S,links_self,links_self]
  omega

theorem links_groups [DecidableEq V] {ι : Type*} {B : ι → Finset V} {J : Finset ι}
    (d : (J : Set ι).PairwiseDisjoint B) :
    links G (J.biUnion B) S = ∑ a ∈ J, links G (B a) S := by
  unfold links
  rw [sum_biUnion d]

theorem Thin.six_mass (h : TriangleFreeOn G S) (n : S.card = 6) : mass G S ≤ 18 := by
  obtain ⟨v,m,mx⟩ := exists_max_image S (fun x => (neighborsIn G S x).card)
    (card_pos.mp (by omega))
  let B := neighborsIn G S v
  have sub : B ⊆ S := filter_subset _ _
  have eq : S \ B ∪ B = S := sdiff_union_of_subset sub
  have dis : Disjoint (S \ B) B := sdiff_disjoint
  have l : links G (S \ B) S ≤ (S \ B).card * B.card := by
    have u := sum_le_sum (s := S \ B) (fun i a => mx i (mem_sdiff.mp a).1)
    rw [sum_const,smul_eq_mul] at u
    exact u
  have b : links G B S ≤ links G (S \ B) S := by
    have t := links_mono (G := G) (U := S \ B) sub
    rw [links_flip G S] at t
    calc
      links G B S = links G B (S \ B ∪ B) := congrArg (links G B) eq.symm
      _ ≤ _ := by
        rw [links_split dis,links_independent (neighbors_independent h m),add_zero]
        exact t
  have t := links_add (G := G) (U := S) dis
  rw [eq,links_self] at t
  rw [card_sdiff_of_subset sub,n] at l
  have ub : B.card ≤ 6 := (card_le_card sub).trans n.le
  generalize B.card = j at *
  interval_cases j <;> omega

open Frozen
variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

theorem Frozen.group_partition (L : Fin 34 → Finset (Fin 6)) :
    ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (group L) :=
  fun _ _ _ _ e => groups_disjoint e

theorem Frozen.private_total (L : Fin 34 → Finset (Fin 6)) :
    (once L).card = ∑ i, (group L i).card := card_biUnion (group_partition L)

theorem Frozen.Rows.private_full (r : Rows A L) (n : (once L).card = 24) (i) :
    (group L i).card = 4 := by
  by_contra ne
  have t := sum_lt_sum (s := univ) (fun b _ => r.private_cap b)
    ⟨i,mem_univ _,lt_of_le_of_ne (r.private_cap i) ne⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Frozen.private_total] at t
  omega

theorem Frozen.Profile.private_mass (h : Profile A L) :
    mass A (once L) ≤ 120 + mass A (blank L) + mass A (twice L) +
      2 * links A (blank L) (twice L) := by
  have t := links_add (G := A) (U := univ) (Frozen.parts L).2
  rw [← h.partition,links_self] at t
  have high := h.high
  have u := links_split (G := A) (U := blank L ∪ twice L) (Frozen.parts L).2
  have v := links_split (G := A) (U := once L) (Frozen.parts L).2
  rw [← h.partition,links_self,links_join (Frozen.parts L).1,links_flip A _ (once L)] at u
  rw [← h.partition,links_self] at v
  have upper := sum_le_sum (s := once L) (fun x _ => h.thin.deg (mem_univ x))
  change links A (once L) univ ≤ _ at upper
  rw [sum_const,smul_eq_mul,once,card_biUnion (group_partition L),
    sum_congr rfl (fun a _ => h.size a),sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at upper
  unfold once at *
  omega

theorem Frozen.Profile.blank_mass (h : Profile A L) :
    mass A (blank L) + links A (blank L) (twice L) + links A (once L) (blank L) ≤ 32 := by
  have t := links_split (G := A) (U := blank L) (Frozen.parts L).2
  rw [← h.partition,links_split (Frozen.parts L).1,links_self,links_flip A _ (once L)] at t
  have upper := sum_le_sum (s := blank L) (fun x _ => h.thin.deg (mem_univ x))
  rw [sum_const,smul_eq_mul,h.four] at upper
  rw [← t]
  exact upper

theorem Frozen.Profile.hits (h : Profile A L) {x} (m : x ∈ blank L) :
    6 ≤ (neighborsIn A (once L) x).card := by
  have each (a : Fin 6) (_ : a ∈ (univ : Finset (Fin 6))) :
      1 ≤ links A (group L a) {x} := by
    rw [links_flip,links,sum_singleton]
    exact h.contact m (h.size a)
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← links_groups (group_partition L),
    links_flip,links,sum_singleton] at t
  exact t

theorem Frozen.Profile.spare (h : Profile A L) {x} (m : x ∈ blank L) :
    (neighborsIn A (twice L) x).card ≤ 2 := by
  have t := links_split (G := A) (U := {x}) (Frozen.parts L).2
  rw [← h.partition,links_split (Frozen.parts L).1] at t
  simp only [links,sum_singleton] at t
  have := h.hits m
  have := h.thin.deg (mem_univ x)
  omega

end Erdos151
