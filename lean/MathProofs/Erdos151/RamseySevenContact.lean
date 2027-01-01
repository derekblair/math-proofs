import MathProofs.Erdos151.RamseyClassSound

/-! Deleting a member of a label class and its blank neighbors (§84).
All masses count both orientations. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {K : Finset (Fin 6)} {z : Fin 34}

theorem Frozen.Rows.blank_neighbor (h : Rows A L) (seven : (blank L).card = 7)
    {x} (hx : x ∈ blank L) : 1 ≤ (neighborsIn A (blank L) x).card := by
  have small := (edge_bounds 2 (by decide) (h.blanks.away hx)).1
  have size := dual_size (G := A) hx
  have c : cutoff 2 = 6 := by decide
  omega

/-- Drop vertices on one side that meet the other side. -/
theorem Frozen.Rows.private_cost (h : Rows A L) {D : Finset (Fin 34)}
    (sub : D ⊆ blank L) (ind : Independent A D) (a : Fin 6) :
    D.card + (group L a).card - 4 ≤ links A (group L a) D := by
  let T := D.filter fun x => (neighborsIn A (group L a) x).card = 0
  have st : T ⊆ D := filter_subset _ _
  have avoid {x y} (hx : x ∈ T) (hy : y ∈ group L a) (e : A.Adj x y) : False :=
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp hx).2))
      ⟨y, mem_neighbors.mpr ⟨hy,e⟩⟩
  obtain ⟨small, free⟩ := h.private_part a
  have cap := small.cap (T ∪ group L a) (union_subset_union (st.trans sub) Subset.rfl) (by
    intro x y hx hy e
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · exact ind (st i) (st j) e
    · exact avoid i j e
    · exact avoid j i e.symm
    · exact free i j e)
  rw [card_union_of_disjoint ((blank_disjoint L a).mono_left (st.trans sub))] at cap
  have each (x) (_ : x ∈ D) :
      1 ≤ (neighborsIn A (group L a) x).card +
        if (neighborsIn A (group L a) x).card = 0 then 1 else 0 := by split <;> omega
  have t := sum_le_sum each
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← card_filter] at t
  change D.card ≤ links A D (group L a) + T.card at t
  rw [links_flip]
  omega

theorem Frozen.Rows.contact_loss (h : Rows A L) (seven : (blank L).card = 7)
    (hz : L z = K) (hk : 2 ≤ K.card) :
    let D := neighborsIn A (blank L) z
    2 * D.card + (∑ a ∈ K, (D.card + (group L a).card - 4)) ≤ links A D (Frozen.inside L K) := by
  let D := neighborsIn A (blank L) z
  let P := K.biUnion (group L)
  have sub : D ⊆ blank L := filter_subset _ _
  have ind : Independent A D := by
    intro x y hx hy
    exact neighbors_independent h.thin.tf (mem_univ z)
      (mem_neighbors.mpr ⟨mem_univ _, (mem_neighbors.mp hx).2⟩)
      (mem_neighbors.mpr ⟨mem_univ _, (mem_neighbors.mp hy).2⟩)
  have part : (↑K : Set (Fin 6)).PairwiseDisjoint (group L) := fun _ _ _ _ p => groups_disjoint p
  have dis : Disjoint (blank L) P := by
    apply disjoint_left.mpr
    intro x hx px
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp px
    exact disjoint_left.mp (blank_disjoint L a) hx ha
  have out : z ∉ blank L ∪ P := by
    have l : 2 ≤ (L z).card := hz.symm ▸ hk
    intro m
    rcases mem_union.mp m with b | p
    · have := (mem_filter.mp b).2
      omega
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp p
    rw [(mem_filter.mp ha).2, card_singleton] at l
    omega
  have inc : (blank L ∪ P) ∪ {z} ⊆ Frozen.inside L K := by
    intro x hx
    apply Frozen.mem_inside.mpr
    rcases mem_union.mp hx with b | m
    · rcases mem_union.mp b with b | p
      · rw [card_eq_zero.mp (mem_filter.mp b).2]
        exact empty_subset _
      obtain ⟨a, ha, ga⟩ := mem_biUnion.mp p
      rw [(mem_filter.mp ga).2]
      exact singleton_subset_iff.mpr ha
    rw [mem_singleton.mp m, hz]
  have b := sum_le_sum (s := D) (fun x hx => h.blank_neighbor seven (sub hx))
  rw [sum_const, smul_eq_mul, mul_one] at b
  change D.card ≤ links A D (blank L) at b
  have zc : links A {z} D = D.card := by
    unfold links
    rw [sum_singleton]
    have eq : neighborsIn A D z = D := by
      ext x
      exact ⟨fun m => (mem_neighbors.mp m).1, fun m => mem_neighbors.mpr ⟨m,(mem_neighbors.mp m).2⟩⟩
    rw [eq]
  have p := sum_le_sum (s := K) (fun a _ => h.private_cost sub ind a)
  rw [← links_groups part] at p
  have t := links_mono (G := A) (U := D) inc
  rw [links_add (disjoint_singleton_right.mpr out), links_add dis, zc, links_flip A (blank L),
    links_flip A (Frozen.inside L K)] at t
  change (∑ a ∈ K, (D.card + (group L a).card - 4)) ≤ links A P D at p
  change 2 * D.card + (∑ a ∈ K, (D.card + (group L a).card - 4)) ≤ links A D (Frozen.inside L K)
  omega

/-- Half the mass lost or retained, as a function of blank degree. -/
def Frozen.contactFloor (L : Fin 34 → Finset (Fin 6)) (K : Finset (Fin 6)) (d : ℕ) : ℕ :=
  (least (2 + K.card) ((Frozen.inside L K).card - 1 - d)).getD 0 +
    2 * d + ∑ a ∈ K, (d + (group L a).card - 4)

def Frozen.allowedDegree (L : Fin 34 → Finset (Fin 6)) (K : Finset (Fin 6)) (d : ℕ) : Prop :=
  d ≤ 3 ∧ (Frozen.inside L K).card - 1 - d < cutoff (2 + K.card)

variable {X : Fin 34 → Finset (Fin 34)}

theorem Frozen.contact_point (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (seven : (blank L).card = 7) (hk : 2 ≤ K.card) (hz : z ∈ cls L K) :
    let d := (neighborsIn r.graph (blank L) z).card
    allowedDegree L K d ∧ 2 * contactFloor L K d ≤ mass r.graph (Frozen.inside L K) := by
  have h := of_layer r ok
  have eq := mem_cls.mp hz
  have mz : z ∈ Frozen.inside L K := Frozen.mem_inside.mpr (by rw [eq])
  have ne : neighborsIn r.graph (Frozen.inside L K) z = neighborsIn r.graph (blank L) z := by
    ext x
    rw [mem_neighbors, mem_neighbors, Frozen.mem_inside, blank_cls, mem_cls]
    constructor
    · rintro ⟨s,e⟩
      exact ⟨eq_empty_iff_forall_notMem.mpr fun a ha =>
        disjoint_left.mp (h.apart z x e) (eq.symm ▸ s ha) ha,e⟩
    · rintro ⟨b,e⟩
      exact ⟨by rw [b]; exact empty_subset _,e⟩
  have t := thin_inside ok r rfl K
  have split := t.mass_split mz
  unfold rowsum at split
  rw [ne] at split
  have size := dual_size (G := r.graph) mz
  rw [ne] at size
  have sz : (dual r.graph (Frozen.inside L K) z).card =
      (Frozen.inside L K).card - 1 - (neighborsIn r.graph (blank L) z).card := by omega
  rw [show 3 + K.card = 2 + K.card + 1 by omega] at t
  have bound : 2 + K.card ≤ 9 := by have := cards_le_six K; omega
  have away := t.away mz
  have small := (edge_bounds _ bound away).1
  rw [sz] at small
  have f := Thin.floors bound away sz small
  have loss := h.contact_loss seven eq hk
  unfold links at loss
  refine ⟨⟨h.blanks.cap _ (filter_subset _ _) ?_, small⟩, ?_⟩
  · intro x y hx hy
    exact neighbors_independent h.thin.tf (mem_univ z)
      (mem_neighbors.mpr ⟨mem_univ _, (mem_neighbors.mp hx).2⟩)
      (mem_neighbors.mpr ⟨mem_univ _, (mem_neighbors.mp hy).2⟩)
  · unfold contactFloor
    dsimp only at loss
    omega

/-- Both degree bounds for the blank-to-class edge count. -/
theorem Frozen.contact_range (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (seven : (blank L).card = 7) (hk : 2 ≤ K.card)
    (low : ℕ) (lower : ∀ d, allowedDegree L K d → low ≤ d) :
    (cls L K).card * low ≤ links r.graph (cls L K) (blank L) ∧
    links r.graph (cls L K) (blank L) ≤ (cls L K).card * 3 := by
  have l := sum_le_sum (s := cls L K) fun x hx =>
    lower _ (contact_point r ok seven hk hx).1
  have u := sum_le_sum (s := cls L K) fun x hx =>
    (contact_point r ok seven hk hx).1.1
  rw [sum_const, smul_eq_mul] at l u
  exact ⟨l,u⟩

/-- Integer coefficients allow rational slopes after clearing denominators. -/
theorem Frozen.contact_line (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (seven : (blank L).card = 7) (hk : 2 ≤ K.card)
    (p b : ℤ) (q : ℕ)
    (line : ∀ d, allowedDegree L K d → b + p * d ≤ (q : ℤ) * contactFloor L K d) :
    2 * ((cls L K).card * b + p * (links r.graph (cls L K) (blank L) : ℤ)) ≤
      (cls L K).card * ((q : ℤ) * (mass r.graph (Frozen.inside L K) : ℤ)) := by
  have each (x) (hx : x ∈ cls L K) :
      2 * (b + p * (neighborsIn r.graph (blank L) x).card) ≤
        (q : ℤ) * (mass r.graph (Frozen.inside L K) : ℤ) := by
    obtain ⟨ha, hf⟩ := contact_point r ok seven hk hx
    apply le_trans (mul_le_mul_of_nonneg_left (line _ ha) (by decide : (0 : ℤ) ≤ 2))
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    omega
  have total := sum_le_sum each
  rw [← mul_sum, sum_add_distrib, sum_const, sum_const, ← mul_sum, nsmul_eq_mul, nsmul_eq_mul] at total
  unfold links
  rw [Nat.cast_sum]
  exact total

end Erdos151
