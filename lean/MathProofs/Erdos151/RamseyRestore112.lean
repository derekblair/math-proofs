import MathProofs.Erdos151.RamseyContacts112
import MathProofs.Erdos151.RamseySeparation111
import MathProofs.Erdos151.RamseyInside

/-! Restore the four remaining marks at a linked pair. Budget the
incidences of the five surviving doubles in the actual lifted graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Restore112
open Frozen LinkedRows110
open LinkedGraph110 (Point graph price)

local notation "pt" => @Sum.inl Point (Option Mark)
local notation "tag" => (fun a : Mark => @Sum.inr Point (Option Mark) (some a))

variable {X : Point → Finset Point} {L : Point → Finset Mark}
  {U C : Finset Point} {K : Finset Mark} {a b : Mark}

private theorem marked (r : ResidualGraph 118 134 X) {x : Point} (i : x ∈ Frozen.inside L K) :
    neighborsIn (rebuild r L) (K.image tag) (pt x) = (L x).image tag := by
  ext w
  constructor
  · intro j
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    obtain ⟨c,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨c,e,rfl⟩
  intro j
  obtain ⟨c,k,rfl⟩ := mem_image.mp j
  exact mem_neighbors.mpr ⟨mem_image.mpr ⟨c,Frozen.mem_inside.mp i k,rfl⟩,k⟩

theorem labels (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (h : Double106.Layout r.graph L) (m : K.card = 4)
    (size : (Frozen.inside L K).card = 23) (five : C.card = 5)
    (sub : C ⊆ twice L) (surv : C ⊆ Frozen.inside L K) :
    Linked110.Labels (rebuild r L) (lifted L K) (C.image pt) (K.image tag) := by
  have thin := rebuild_thin_inside ok r K
  rw [m] at thin
  refine ⟨thin,?_,?_,?_,?_,?_,pt_mark_disjoint _ _,?_,?_⟩
  · rw [lifted,card_union_of_disjoint (pt_mark_disjoint _ _),
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective,size,m]
  · rw [card_image_of_injective _ Sum.inl_injective,five]
  · rw [card_image_of_injective _ mark_injective,m]
  · exact (image_subset_image surv).trans subset_union_left
  · exact subset_union_right
  · intro x i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    rw [marked r (surv j),card_image_of_injective _ mark_injective]
    exact (mem_filter.mp (sub j)).2
  intro x i y j same
  obtain ⟨u,p,rfl⟩ := mem_image.mp i
  obtain ⟨v,q,rfl⟩ := mem_image.mp j
  rw [marked r (surv p),marked r (surv q)] at same
  exact congrArg pt (h.unique (sub p) (image_injective mark_injective same))

/-- Neighbors lost with U and those kept in the restoration use at most
nine places per double. -/
theorem balance (r : ResidualGraph 118 134 X) (h : Rows r.graph L)
    (eq : Frozen.inside L K = univ \ U) (sub : C ⊆ Frozen.inside L K) :
    links r.graph U C + links (rebuild r L) (C.image pt) (lifted L K) ≤ C.card * 9 := by
  have line (x) (i : x ∈ C) :
      (neighborsIn r.graph U x).card +
        (neighborsIn (rebuild r L) (lifted L K) (pt x)).card ≤ 9 := by
    rw [neighbors_lifted r x (sub i),card_union_of_disjoint (pt_mark_disjoint _ _),
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective]
    have left : neighborsIn r.graph U x = X x ∩ U := by
      ext y
      rw [mem_neighbors,mem_inter]
      exact and_comm
    have right : X x ∩ Frozen.inside L K = X x \ U := by
      ext y
      simp [eq]
    have all : neighborsIn r.graph univ x = X x := by
      ext y
      rw [mem_neighbors]
      exact ⟨And.right,fun j => ⟨mem_univ _,j⟩⟩
    have cost := h.degree x
    rw [all] at cost
    rw [left,right,← add_assoc,card_inter_add_card_sdiff]
    exact cost
  have t := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul] at t
  rw [links_flip r.graph,links,links,sum_image Sum.inl_injective.injOn]
  exact t

set_option maxHeartbeats 1000000 in
theorem capacity (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (h : Double106.Layout r.graph L) (small : ∀ x, (L x).card ≤ 2)
    (ga : Good (graph L) a) (gb : Good (graph L) b) (e : (graph L).Adj a b) (z : Point) :
    let U := row L a ∪ row L b
    let C := twice L \ U
    links r.graph U C + (neighborsIn r.graph C z).card ≤ 25 := by
  intro U C
  let K := univ \ ({a,b} : Finset Mark)
  have eq : Frozen.inside L K = univ \ U := by
    ext x
    rw [Frozen.mem_inside,mem_sdiff,mem_union]
    simp only [row,mem_filter,mem_univ,true_and]
    constructor
    · intro sub hit
      rcases hit with i|j
      · exact (mem_sdiff.mp (sub i)).2 (mem_insert_self _ _)
      exact (mem_sdiff.mp (sub j)).2 (by simp)
    intro miss c i
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact miss (.inl i)
    exact miss (.inr i)
  have four : K.card = 4 := by
    unfold K
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_pair_eq_two_iff.mpr e.ne]
  have size : (Frozen.inside L K).card = 23 := by
    have t := card_union_add_card_inter (row L a) (row L b)
    rw [LinkedGraph110.length h small a,LinkedGraph110.length h small b,ga.1,gb.1,
      LinkedGraph110.overlap h small e.ne,ite_eq_left e] at t
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold U
    omega
  have five : C.card = 5 := Contacts112.five h small ga gb e
  have sub : C ⊆ Frozen.inside L K := by
    rw [eq]
    exact fun _ i => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp i).2⟩
  have lab := labels r ok h four size five sdiff_subset sub
  have free : Independent (rebuild r L) ((neighborsIn r.graph C z).image pt) := by
    intro x y i j
    obtain ⟨u,p,rfl⟩ := mem_image.mp i
    obtain ⟨v,q,rfl⟩ := mem_image.mp j
    exact h.rows.thin.tf (mem_univ z) (mem_univ u) (mem_univ v)
      (mem_neighbors.mp p).2 (mem_neighbors.mp q).2
  have lo := Separation111.degree_sum lab (image_subset_image (filter_subset _ _)) free
  rw [card_image_of_injective _ Sum.inl_injective] at lo
  have hi := balance r h.rows eq sub
  rw [five] at hi
  unfold neighborsIn
  omega

theorem impossible (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (h : Double106.Layout r.graph L) (small : ∀ x, (L x).card ≤ 2)
    (t : (blank L).card = 2) (p : Data (graph L) (price r.graph L)) : False := by
  obtain ⟨a,b,ga,gb,e,low⟩ := p.nine
  obtain ⟨z,lab⟩ := (LinkedGraph110.shared (L := L) e.ne).mp e
  have high := Contacts112.upper h small t ga gb e lab
  have cap := capacity r ok h small ga gb e z
  dsimp only at high cap
  omega

end Erdos151.Restore112
