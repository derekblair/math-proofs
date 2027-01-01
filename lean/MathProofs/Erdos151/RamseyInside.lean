import MathProofs.Erdos151.RamseyClasses

/-! The vertices with labels inside a set K of marks, together with
the marks of K, form a graph with independence number 3 + |K| after
the root and the marks are restored. Its degree sum is the degree sum
of the residual part plus twice the label incidences. -/
open Finset
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {K : Finset (Fin 6)}

local notation "W" => Fin 34 ⊕ Option (Fin 6)
local notation "pt" => @Sum.inl (Fin 34) (Option (Fin 6))
local notation "mark" => (fun a : Fin 6 => @Sum.inr (Fin 34) (Option (Fin 6)) (some a))

/-- The vertices with labels inside K together with the marks of K. -/
def Frozen.lifted (L : Fin 34 → Finset (Fin 6)) (K : Finset (Fin 6)) : Finset W :=
  (inside L K).image pt ∪ K.image mark

theorem Frozen.mem_lifted {w : W} : w ∈ lifted L K ↔
    (∃ x ∈ inside L K, pt x = w) ∨ ∃ a ∈ K, mark a = w := by
  simp [lifted, mem_image]

theorem Frozen.mem_lifted_pt (x : Fin 34) : pt x ∈ lifted L K ↔ x ∈ inside L K := by
  rw [mem_lifted]
  constructor
  · rintro (⟨y, si, h⟩ | ⟨_, _, h⟩)
    · exact Sum.inl.inj h ▸ si
    · exact (Sum.inr_ne_inl h).elim
  · intro si
    exact Or.inl ⟨x, si, rfl⟩

theorem Frozen.mem_lifted_mark (a : Fin 6) : mark a ∈ lifted L K ↔ a ∈ K := by
  rw [mem_lifted]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨b, kb, h⟩)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Option.some.inj (Sum.inr.inj h)) ▸ kb
  · intro kb
    exact Or.inr ⟨a, kb, rfl⟩

theorem Frozen.root_not_lifted : @Sum.inr (Fin 34) (Option (Fin 6)) none ∉ lifted L K := by
  rw [mem_lifted]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sum.inl_ne_inr h
  · exact Option.some_ne_none _ (Sum.inr.inj h)

theorem Frozen.mark_injective : Function.Injective mark :=
  fun _ _ e => Option.some.inj (Sum.inr.inj e)

/-- Residual vertices and marks are different vertices of the lifted graph. -/
theorem Frozen.pt_mark_disjoint (S : Finset (Fin 34)) (T : Finset (Fin 6)) :
    Disjoint (S.image pt) (T.image mark) := by
  apply disjoint_left.mpr
  intro w p q
  obtain ⟨a, ha, rfl⟩ := mem_image.mp p
  obtain ⟨b, hb, h⟩ := mem_image.mp q
  exact Sum.inr_ne_inl h

theorem Frozen.lifted_disjoint : Disjoint ((inside L K).image pt) (K.image mark) :=
  pt_mark_disjoint _ _

theorem Frozen.pt_of_mem {S : Finset W} {x : Fin 34}
    (m : x ∈ univ.filter (fun x => pt x ∈ S)) : pt x ∈ S := (mem_filter.mp m).2

theorem Frozen.mem_pt {S : Finset W} {x : Fin 34} (m : pt x ∈ S) :
    x ∈ univ.filter (fun x => pt x ∈ S) := mem_filter.mpr ⟨mem_univ _, m⟩

theorem Frozen.mem_of_mark {S : Finset W} {a : Fin 6} (m : a ∈ K.filter (fun a => mark a ∈ S)) :
    mark a ∈ S := (mem_filter.mp m).2

theorem Frozen.mark_of_mem {S : Finset W} {a : Fin 6} (ka : a ∈ K) (m : mark a ∈ S) :
    a ∈ K.filter (fun a => mark a ∈ S) := mem_filter.mpr ⟨ka, m⟩

set_option synthInstance.maxSize 2048 in
/-- Restoring the marks does not add to the independence number. -/
theorem Frozen.rebuild_thin_inside (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (K : Finset (Fin 6)) :
    Thin (rebuild r L) (lifted L K) (3 + K.card) := by
  have h := of_layer r ok
  have full := rebuild_thin ok r
  refine ⟨fun _ _ _ a b c => full.tf (subset_univ _ a) (subset_univ _ b) (subset_univ _ c), ?_⟩
  intro S sub i
  have part : S ⊆ (univ.filter (fun x => pt x ∈ S)).image pt ∪
      (K.filter (fun a => mark a ∈ S)).image mark := by
    intro w m
    have ml := sub m
    rw [mem_lifted] at ml
    rcases ml with ⟨x, _, h⟩ | ⟨a, ka, h⟩
    · have ms : pt x ∈ S := by rw [h]; exact m
      exact mem_union_left _ (mem_image.mpr ⟨x, mem_pt ms, h⟩)
    · have ms : mark a ∈ S := by rw [h]; exact m
      exact mem_union_right _ (mem_image.mpr ⟨a, mark_of_mem ka ms, h⟩)
  have ind : Independent r.graph (univ.filter (fun x => pt x ∈ S)) := by
    intro x y u v e
    exact i (pt_of_mem u) (pt_of_mem v) e
  have insideI (x) (m : x ∈ univ.filter (fun x => pt x ∈ S)) : L x ⊆ K :=
    mem_inside.mp (mem_lifted_pt x |>.mp (sub (pt_of_mem m)))
  have dis : Disjoint (K.filter (fun a => mark a ∈ S))
      ((univ.filter (fun x => pt x ∈ S)).biUnion L) := by
    apply disjoint_left.mpr
    intro a v u
    obtain ⟨x, t, e⟩ := mem_biUnion.mp u
    exact i (mem_of_mark v) (pt_of_mem t) e
  have jk : K.filter (fun a => mark a ∈ S) ⊆ K := filter_subset _ _
  have c : S.card ≤ (univ.filter (fun x => pt x ∈ S)).card +
      (K.filter (fun a => mark a ∈ S)).card := by
    refine (card_le_card part).trans ((card_union_le _ _).trans ?_)
    rw [card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ mark_injective]
  have marks := h.marks (univ.filter (fun x => pt x ∈ S)) ind
  have sub' : (univ.filter (fun x => pt x ∈ S)).biUnion L ⊆
      K \ K.filter (fun a => mark a ∈ S) := by
    intro b u
    obtain ⟨x, t, e⟩ := mem_biUnion.mp u
    refine mem_sdiff.mpr ⟨insideI x t e, ?_⟩
    intro j
    exact disjoint_left.mp dis j (mem_biUnion.mpr ⟨x, t, e⟩)
  have bound : ((univ.filter (fun x => pt x ∈ S)).biUnion L).card +
      (K.filter (fun a => mark a ∈ S)).card ≤ K.card := by
    have t := card_le_card sub'
    have h3 : (K.filter (fun a => mark a ∈ S)).card ≤ K.card := card_le_card jk
    rw [card_sdiff, inter_comm, inter_eq_right.mpr jk] at t
    omega
  omega

/-- The neighbors of a residual vertex among the lifted set. -/
theorem Frozen.neighbors_lifted (r : ResidualGraph 118 134 X) (x : Fin 34) (m : x ∈ inside L K) :
    neighborsIn (rebuild r L) (lifted L K) (pt x) =
      ((X x ∩ inside L K).image pt) ∪ (L x).image mark := by
  ext w
  constructor
  · intro u
    obtain ⟨ml, e⟩ := mem_neighbors.mp u
    rcases mem_lifted.mp ml with ⟨y, si, h⟩ | ⟨a, ka, h⟩
    · rw [← h] at e
      simp only [rebuild, edges] at e
      exact mem_union_left _ (mem_image.mpr ⟨y, mem_inter.mpr ⟨e, si⟩, h⟩)
    · rw [← h] at e
      simp only [rebuild, edges] at e
      exact mem_union_right _ (mem_image.mpr ⟨a, e, h⟩)
  · intro u
    rw [mem_union] at u
    rcases u with p|p
    · obtain ⟨y, hy, h⟩ := mem_image.mp p
      obtain ⟨ex, si⟩ := mem_inter.mp hy
      have hw : pt y = w := h
      subst hw
      refine mem_neighbors.mpr ⟨mem_lifted_pt y |>.mpr si, ?_⟩
      simp only [rebuild, edges]
      exact ex
    · obtain ⟨a, la, h⟩ := mem_image.mp p
      have hw : mark a = w := h
      subst hw
      refine mem_neighbors.mpr ⟨mem_lifted_mark a |>.mpr (mem_inside.mp m la), ?_⟩
      simp only [rebuild, edges]
      exact la

/-- The neighbors of a mark among the lifted set. -/
theorem Frozen.neighbors_lifted_mark (r : ResidualGraph 118 134 X) (a : Fin 6) :
    neighborsIn (rebuild r L) (lifted L K) (mark a) =
      ((inside L K).filter (fun x => a ∈ L x)).image pt := by
  ext w
  rcases w with x|(_|b)
  · simp only [mem_neighbors, mem_image, mem_filter, rebuild, edges, mem_lifted_pt, Sum.inl.injEq,
      exists_eq_right]
  · simp [mem_neighbors, rebuild, edges, root_not_lifted]
  · simp [mem_neighbors, rebuild, edges]

/-- The degree sum of the lifted set counts every label incidence twice. -/
theorem Frozen.rebuild_mass_inside (r : ResidualGraph 118 134 X) (L : Fin 34 → Finset (Fin 6))
    (K : Finset (Fin 6)) :
    mass (rebuild r L) (lifted L K) = mass r.graph (inside L K) + 2 * ∑ x ∈ inside L K, (L x).card := by
  have point (x) (m : x ∈ inside L K) :
      (neighborsIn (rebuild r L) (lifted L K) (pt x)).card =
        (X x ∩ inside L K).card + (L x).card := by
    rw [neighbors_lifted r x m, card_union_of_disjoint (pt_mark_disjoint _ _),
      card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ mark_injective]
  have markpoint (a) (m : a ∈ K) :
      (neighborsIn (rebuild r L) (lifted L K) (mark a)).card =
        ∑ x ∈ inside L K, if a ∈ L x then 1 else 0 := by
    rw [neighbors_lifted_mark r a, card_image_of_injective _ Sum.inl_injective, Finset.sum_boole,
      Nat.cast_id]
  have residual : mass r.graph (inside L K) = ∑ x ∈ inside L K, (X x ∩ inside L K).card := by
    unfold mass
    apply sum_congr rfl
    intro x m
    have nb : neighborsIn r.graph (inside L K) x = (inside L K).filter (fun y => y ∈ X x) := by
      ext y
      rw [mem_neighbors, mem_filter]
      exact Iff.rfl
    rw [nb, filter_mem_eq_inter, inter_comm]
  have swap : (∑ a ∈ K, ∑ x ∈ inside L K, if a ∈ L x then 1 else 0) =
      ∑ x ∈ inside L K, (L x).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x m
    rw [card_eq_sum_ones (L x)]
    have hs : (∑ b ∈ L x, if b ∈ L x then 1 else 0) = ∑ b ∈ K, if b ∈ L x then 1 else 0 :=
      sum_subset (mem_inside.mp m) (fun b _ h => by simp [h])
    rw [← hs]
    simp
  have su (f : W → ℕ) : ∑ w ∈ lifted L K, f w =
      ∑ w ∈ (inside L K).image pt, f w + ∑ w ∈ K.image mark, f w := sum_union lifted_disjoint
  rw [show mass (rebuild r L) (lifted L K) =
      ∑ w ∈ lifted L K, (neighborsIn (rebuild r L) (lifted L K) w).card from rfl,
    su, sum_image (s := inside L K) Sum.inl_injective.injOn,
    sum_image (s := K) mark_injective.injOn, sum_congr rfl point, sum_congr rfl markpoint,
    residual, swap, sum_add_distrib]
  omega

end Erdos151
