import MathProofs.Erdos151.RamseyPrivate

/-! The reverse direction of the frozen test. Restore the root and its six
neighbors so that a successful labeling can be examined at a different root. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

def Frozen.row (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) := univ.filter fun i => a ∈ L i

open Frozen
variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

local notation "W" => Fin 34 ⊕ Option (Fin 6)
local notation "pt" => @Sum.inl (Fin 34) (Option (Fin 6))
local notation "tag" => @Sum.inr (Fin 34) (Option (Fin 6))
local notation "root" => tag none
local notation "mark" => (fun a : Fin 6 => tag (some a))

def Frozen.edges (X : Fin 34 → Finset (Fin 34)) (L : Fin 34 → Finset (Fin 6)) :
    W → W → Prop
  | .inl x, .inl y => y ∈ X x
  | .inl x, .inr (some a) | .inr (some a), .inl x => a ∈ L x
  | .inr none, .inr (some _) | .inr (some _), .inr none => True
  | _, _ => False

def Frozen.rebuild (r : ResidualGraph 118 134 X) (L : Fin 34 → Finset (Fin 6)) :
    SimpleGraph W where
  Adj := edges X L
  symm := by
    constructor
    rintro (x|(_|a)) (y|(_|b)) e
    · exact (r.edge x y e).1
    all_goals exact e
  loopless := by
    constructor
    rintro (x|(_|a))
    · exact r.loopless x
    all_goals exact id

theorem Frozen.rebuild_thin (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) : Thin (rebuild r L) univ 9 := by
  have h := of_layer r ok
  constructor
  · rintro (x|(_|a)) (y|(_|b)) (z|(_|c)) _ _ _ e f g
    all_goals simp only [rebuild,edges] at e f g
    all_goals first
      | exact disjoint_left.mp (r.edge x y e).2 f g
      | exact disjoint_left.mp (h.apart x y e) f g
      | exact disjoint_left.mp (h.apart x z f) e g
      | exact disjoint_left.mp (h.apart y z g) e f
  intro S _ i
  let I := univ.filter fun x => pt x ∈ S
  let J := univ.filter fun a => mark a ∈ S
  have ind : Independent r.graph I :=
    fun _ _ u v e => i (mem_filter.mp u).2 (mem_filter.mp v).2 e
  have inj : Function.Injective mark :=
    fun _ _ e => Option.some.inj (Sum.inr.inj e)
  by_cases m : root ∈ S
  · have sub : S ⊆ insert root (I.image pt) := by
      rintro (x|(_|a)) u
      · exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩)
      · exact mem_insert_self _ _
      · exact (i m u trivial).elim
    have c := (card_le_card sub).trans (card_insert_le _ _)
    have := h.thin.cap I (subset_univ I) ind
    have := card_image_le (s := I) (f := pt)
    omega
  · have sub : S ⊆ I.image pt ∪ J.image mark := by
      rintro (x|(_|a)) u
      · exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩)
      · exact (m u).elim
      · exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩)
    have dis : Disjoint J (I.biUnion L) := by
      apply disjoint_left.mpr
      intro a v u
      obtain ⟨x,t,e⟩ := mem_biUnion.mp u
      exact i (mem_filter.mp t).2 (mem_filter.mp v).2 e
    have sz := card_le_univ (J ∪ I.biUnion L)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at sz
    have c := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ inj] at c
    have := h.marks I ind
    omega

theorem Frozen.rebuild_cover (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) : CoversAway (rebuild r L) univ root := by
  obtain ⟨_,_,pairs,cross,_⟩ := conditions ok
  rintro (x|(_|a)) (y|(_|b)) _ _ m n ne no
  · rcases pairs x y (fun e => ne (congrArg pt e)) no with p|p
    · obtain ⟨z,u,v⟩ := not_disjoint_iff.mp p
      exact ⟨pt z,mem_univ _,u,v⟩
    · obtain ⟨a,u,v⟩ := not_disjoint_iff.mp p
      exact ⟨mark a,mem_univ _,u,v⟩
  · exact (n rfl).elim
  · obtain ⟨z,u,v⟩ := cross x b no
    exact ⟨pt z,mem_univ _,u,v⟩
  · exact (m rfl).elim
  · exact (m rfl).elim
  · exact (m rfl).elim
  · obtain ⟨z,u,v⟩ := cross y a no
    exact ⟨pt z,mem_univ _,v,u⟩
  · exact (n rfl).elim
  · exact ⟨root,mem_univ _,trivial,trivial⟩

theorem Frozen.mark_degree (r : ResidualGraph 118 134 X) (L : Fin 34 → Finset (Fin 6))
    (a : Fin 6) : (neighborsIn (rebuild r L) univ (mark a)).card = (row L a).card + 1 := by
  have eq : neighborsIn (rebuild r L) univ (mark a) = insert root ((row L a).image pt) := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_neighbors,rebuild,edges,row]
  rw [eq,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective]

theorem Frozen.root_data (r : ResidualGraph 118 134 X) (L : Fin 34 → Finset (Fin 6)) :
    (neighborsIn (rebuild r L) univ root).card = 6 ∧
    mass (rebuild r L) (dual (rebuild r L) univ root) = ∑ i, (X i).card := by
  have nb : neighborsIn (rebuild r L) univ root = univ.image mark := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_neighbors,rebuild,edges]
  have du : dual (rebuild r L) univ root = univ.image pt := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_dual,rebuild,edges]
  have inj : Function.Injective mark := fun _ _ e => Option.some.inj (Sum.inr.inj e)
  constructor
  · rw [nb,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · unfold mass
    rw [du,sum_image Sum.inl_injective.injOn]
    apply sum_congr rfl
    intro i _
    have eq : neighborsIn (rebuild r L) (univ.image pt) (pt i) = (X i).image pt := by
      ext u
      rcases u with x|(_|b) <;> simp [mem_neighbors,rebuild,edges]
    rw [eq,card_image_of_injective _ Sum.inl_injective]

end Erdos151
