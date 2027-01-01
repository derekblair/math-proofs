import MathProofs.HasseJump.BagSelectTrace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-! # Counting boundary trace families by partitions

Label each visible member of a side by the least visible member of
its component. A proper nonempty subset of the visible side can occur
precisely when it is a union of label classes. In this case both flags
must be true. The two extreme masks need only two additional bits in
total, even if arbitrarily many components have already disappeared.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

variable {n : ℕ} {G : Graph n} {A X D : Area n} {x y : Fin n}

private theorem same_liveSide (sym : ∀ x y, G x y = G y x) (mx : x ∈ X)
    (hit : y ∈ liveSide G X x) : liveSide G X x = liveSide G X y := by
  obtain ⟨my,eq | path⟩ := (mem_liveSide mx).mp hit
  · rw [eq]
  have back : x ∈ liveSide G X y := (mem_liveSide my).mpr ⟨mx,.inr (path.flip sym)⟩
  exact Subset.antisymm ((liveSide_closed my).contains back mx)
    ((liveSide_closed mx).contains hit my)

private def firstVisible (A Q : Area n) : Option ↥A :=
  if h : (Q ∩ A).Nonempty then
    some ⟨(Q ∩ A).min' h,(mem_inter.mp ((Q ∩ A).min'_mem h)).2⟩
  else none

def visibleLabel (G : Graph n) (A X : Area n) (v : ↥A) : Option ↥A :=
  if v.val ∈ X then firstVisible A (liveSide G X v.val) else none

private theorem label_hit (v : ↥A) (m : v.val ∈ X) :
    ∃ a : ↥A, visibleLabel G A X v = some a ∧ a.val ∈ liveSide G X v.val := by
  let Q := liveSide G X v.val
  have ne : (Q ∩ A).Nonempty :=
    ⟨v.val,mem_inter.mpr ⟨(mem_liveSide m).mpr ⟨m,.inl rfl⟩,v.property⟩⟩
  rw [visibleLabel,ite_eq_left m,firstVisible,dite_eq_left ne]
  exact ⟨_,rfl,(mem_inter.mp ((Q ∩ A).min'_mem ne)).1⟩

theorem labelled_iff (v : ↥A) : visibleLabel G A X v ≠ none ↔ v.val ∈ X := by
  constructor
  · intro h
    by_contra miss
    exact h (by rw [visibleLabel,ite_eq_right miss])
  intro m
  obtain ⟨a,e,_⟩ := label_hit (G := G) v m
  simp [e]

theorem same_label_iff (sym : ∀ x y, G x y = G y x) (v w : ↥A)
    (mv : v.val ∈ X) (mw : w.val ∈ X) :
    visibleLabel G A X v = visibleLabel G A X w ↔ w.val ∈ liveSide G X v.val := by
  constructor
  · intro eq
    obtain ⟨a,hv,h⟩ := label_hit (G := G) v mv
    obtain ⟨b,hw,k⟩ := label_hit (G := G) w mw
    have ab := Option.some.inj (hv.symm.trans (eq.trans hw))
    subst b
    rw [same_liveSide sym mv h,← same_liveSide sym mw k]
    exact (mem_liveSide mw).mpr ⟨mw,.inl rfl⟩
  intro hit
  rw [visibleLabel,visibleLabel,ite_eq_left mv,ite_eq_left mw,same_liveSide sym mv hit]

def ByClasses (A : Area n) (f : ↥A → Option ↥A) (D : Area n) : Prop :=
  (∀ v : ↥A, v.val ∈ D → f v ≠ none) ∧
  ∀ v w : ↥A, v.val ∈ D → f v = f w → w.val ∈ D

instance (A : Area n) (f : ↥A → Option ↥A) (D : Area n) : Decidable (ByClasses A f D) := by
  unfold ByClasses
  infer_instance

theorem byClasses_iff (sym : ∀ x y, G x y = G y x) (sub : D ⊆ A) :
    ByClasses A (visibleLabel G A X) D ↔ ∃ Y ⊆ X, Closed G X Y ∧ Y ∩ A = D := by
  constructor
  · rintro ⟨live,same⟩
    have inc : D ⊆ X := fun v hv =>
      (labelled_iff ⟨v,sub hv⟩).mp (live ⟨v,sub hv⟩ hv)
    refine ⟨D.biUnion (liveSide G X),?_,?_,?_⟩
    · intro x hx
      obtain ⟨v,hv,m⟩ := mem_biUnion.mp hx
      exact ((mem_liveSide (inc hv)).mp m).1
    · intro x hx y hy e
      obtain ⟨v,hv,m⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨v,hv,liveSide_closed (inc hv) x m y hy e⟩
    ext x
    constructor
    · intro h
      obtain ⟨hx,ma⟩ := mem_inter.mp h
      obtain ⟨v,hv,m⟩ := mem_biUnion.mp hx
      have mx := ((mem_liveSide (inc hv)).mp m).1
      exact same ⟨v,sub hv⟩ ⟨x,ma⟩ hv
        ((same_label_iff sym ⟨v,sub hv⟩ ⟨x,ma⟩ (inc hv) mx).mpr m)
    intro hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,
      (mem_liveSide (inc hx)).mpr ⟨inc hx,.inl rfl⟩⟩,sub hx⟩
  rintro ⟨Y,inc,cl,rfl⟩
  have live (v : ↥A) (m : v.val ∈ Y ∩ A) : visibleLabel G A X v ≠ none :=
    (labelled_iff v).mpr (inc (mem_inter.mp m).1)
  refine ⟨live,?_⟩
  intro v w m eq
  have mv := (mem_inter.mp m).1
  have mw := (labelled_iff (G := G) (X := X) w).mp (eq ▸ live v m)
  exact mem_inter.mpr ⟨cl.contains mv (inc mv) ((same_label_iff sym v w (inc mv) mw).mp eq),
    w.property⟩

private theorem flip_split (sym : ∀ x y, G x y = G y x)
    (m : (D,true,true) ∈ traces G A X) : ((X ∩ A) \ D,true,true) ∈ traces G A X := by
  obtain ⟨Y,sub,cl,eq⟩ := mem_traces.mp m
  simp only [stamp,Prod.mk.injEq,decide_eq_true_eq] at eq
  obtain ⟨same,hit,miss⟩ := eq
  refine mem_traces.mpr ⟨X \ Y,sdiff_subset,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨inside,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hy,fun h => out (cl y h x inside ((sym y x).trans e))⟩
  have vis : (X \ Y) ∩ A = (X ∩ A) \ D := by
    rw [← same]
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [stamp,vis,Finset.sdiff_sdiff_eq_self sub,decide_eq_true hit,decide_eq_true miss]

theorem split_mask_iff (sym : ∀ x y, G x y = G y x) :
    (D,true,true) ∈ traces G A X ↔ D ⊆ A ∧
      (if D = ∅ ∨ D = X ∩ A then (∅,true,true) ∈ traces G A X
        else ByClasses A (visibleLabel G A X) D) := by
  by_cases edge : D = ∅ ∨ D = X ∩ A
  · rw [ite_eq_left edge]
    rcases edge with rfl | rfl
    · exact ⟨fun m => ⟨empty_subset _,m⟩,And.right⟩
    constructor
    · intro m
      exact ⟨inter_subset_right,by simpa only [Finset.sdiff_self] using flip_split sym m⟩
    rintro ⟨_,m⟩
    simpa only [sdiff_empty] using flip_split sym m
  rw [ite_eq_right edge]
  constructor
  · intro m
    obtain ⟨Y,sub,cl,eq⟩ := mem_traces.mp m
    have vis : Y ∩ A = D := (Prod.mk.inj eq).1
    have inc : D ⊆ A := by rw [← vis]; exact inter_subset_right
    exact ⟨inc,(byClasses_iff sym inc).mpr ⟨Y,sub,cl,vis⟩⟩
  rintro ⟨inc,fit⟩
  obtain ⟨Y,sub,cl,vis⟩ := (byClasses_iff sym inc).mp fit
  have hit : Y.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show D ≠ ∅ from fun eq => edge (.inl eq))
    rw [← vis] at hx
    exact ⟨x,(mem_inter.mp hx).1⟩
  have miss : (X \ Y).Nonempty := by
    apply sdiff_nonempty.mpr
    intro back
    exact edge (.inr (by rw [← vis,Subset.antisymm sub back]))
  exact mem_traces.mpr ⟨Y,sub,cl,by rw [stamp,vis,decide_eq_true hit,decide_eq_true miss]⟩

abbrev TraceCode (A : Area n) := (↥A → Option ↥A) × Bool × Bool

def traceCode (G : Graph n) (A X : Area n) : TraceCode A :=
  (visibleLabel G A X,decide X.Nonempty,decide ((∅,true,true) ∈ traces G A X))

def labelledNames (A : Area n) (f : ↥A → Option ↥A) : Area n :=
  (A.attach.filter fun x => f x ≠ none).image Subtype.val

theorem labelledNames_eq : labelledNames A (visibleLabel G A X) = X ∩ A := by
  ext x
  constructor
  · intro m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    exact mem_inter.mpr ⟨(labelled_iff v).mp (mem_filter.mp hv).2,v.property⟩
  intro h
  obtain ⟨mx,ma⟩ := mem_inter.mp h
  exact mem_image.mpr ⟨⟨x,ma⟩,mem_filter.mpr ⟨mem_attach _ _,(labelled_iff _).mpr mx⟩,rfl⟩

/-- The first two records come from the empty and the entire subset.
The remaining records have both flags set. -/
def expandTraces (A : Area n) (c : TraceCode A) : Traces n :=
  let F := labelledNames A c.1
  let split := A.powerset.filter fun D =>
    if D = ∅ ∨ D = F then c.2.2 = true else ByClasses A c.1 D
  insert (∅,false,c.2.1) (insert (F,c.2.1,false) (split.image fun D => (D,true,true)))

theorem expandTraces_eq (sym : ∀ x y, G x y = G y x) :
    expandTraces A (traceCode G A X) = traces G A X := by
  ext t
  simp only [expandTraces,traceCode,labelledNames_eq,mem_insert,mem_image,mem_filter,
    mem_powerset,decide_eq_true_eq,← split_mask_iff sym]
  constructor
  · rintro (rfl | rfl | ⟨D,m,rfl⟩)
    · exact mem_traces.mpr ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,by simp [stamp]⟩
    · exact mem_traces.mpr ⟨X,subset_rfl,fun _ _ _ hy _ => hy,by simp [stamp]⟩
    exact m
  intro h
  obtain ⟨Y,sub,_,rfl⟩ := mem_traces.mp h
  by_cases used : Y.Nonempty
  · by_cases rest : (X \ Y).Nonempty
    · have eq : stamp A X Y = (Y ∩ A,true,true) := by
        rw [stamp,decide_eq_true used,decide_eq_true rest]
      exact .inr (.inr ⟨Y ∩ A,eq ▸ h,eq.symm⟩)
    have back : X ⊆ Y := by
      by_contra miss
      exact rest (sdiff_nonempty.mpr miss)
    have eq := Subset.antisymm sub back
    exact .inr (.inl (by simp [stamp,eq]))
  exact .inl (by simp [stamp,not_nonempty_iff_eq_empty.mp used])

/-- A common bounding family for every graph and side on this boundary.
The algorithm only needs the encountered records. -/
def traceUniverse (A : Area n) : Finset (Traces n) :=
  univ.image (expandTraces A)

theorem mem_traceUniverse (sym : ∀ x y, G x y = G y x) :
    traces G A X ∈ traceUniverse A :=
  mem_image.mpr ⟨traceCode G A X,mem_univ _,expandTraces_eq sym⟩

theorem traceUniverse_card (A : Area n) :
    (traceUniverse A).card ≤ (A.card + 1) ^ A.card * 4 := by
  have bound : (traceUniverse A).card ≤ (univ : Finset (TraceCode A)).card := card_image_le
  simpa only [card_univ,TraceCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_coe,Fintype.card_bool] using bound

theorem traces_card (G : Graph n) (A X : Area n) :
    (traces G A X).card ≤ 2 ^ A.card * 4 := by
  have inside : traces G A X ⊆ A.powerset ×ˢ (univ : Finset (Bool × Bool)) := by
    intro t h
    obtain ⟨Y,_,_,rfl⟩ := mem_traces.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_univ _⟩
  simpa only [card_product,card_powerset,card_univ,Fintype.card_prod,Fintype.card_bool]
    using card_le_card inside

end HasseJump.Frontier.Detour.Select.Colour
