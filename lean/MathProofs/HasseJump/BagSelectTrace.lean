import MathProofs.HasseJump.BagSelectColour

/-! # Boundary traces of unions of components

Record which boundary names belong to a closed subset of a side, and
whether the subset and its complement in the side are nonempty. Two
such records can be joined by matching on the overlap. The flags keep
track even of components with no visible name. The powerset definition
specifies the result on a whole region and initializes individual bags.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
abbrev Trace (n : ℕ) := Area n × Bool × Bool
abbrev Traces (n : ℕ) := Finset (Trace n)

variable {n : ℕ} {G H : Graph n} {V W A B X Y : Area n} {t : Trace n}

def edgeOr (G H : Graph n) : Graph n := fun x y => G x y || H x y

def Supported (G : Graph n) (V : Area n) : Prop :=
  ∀ x y, G x y = true → x ∈ V ∧ y ∈ V

def stamp (A X Y : Area n) : Trace n :=
  (Y ∩ A,decide Y.Nonempty,decide (X \ Y).Nonempty)

def traces (G : Graph n) (B X : Area n) : Traces n :=
  (X.powerset.filter fun Y => ∀ x ∈ Y, ∀ y ∈ X, G x y = true → y ∈ Y).image (stamp B X)

theorem mem_traces :
    t ∈ traces G A X ↔ ∃ Y ⊆ X, Closed G X Y ∧ stamp A X Y = t := by
  simp only [traces,mem_image,mem_filter,mem_powerset,Closed,and_assoc]

/-- A nonempty side with no cut having both parts nonempty. -/
def wholeBit (t : Traces n) : Bool :=
  decide ((∃ u ∈ t, u.2.1 = true) ∧ ∀ u ∈ t, u.2.1 = true → u.2.2 ≠ true)

theorem wholeBit_iff : wholeBit (traces G A X) = true ↔ Whole G X := by
  rw [wholeBit,decide_eq_true_eq]
  have self : stamp A X X ∈ traces G A X :=
    mem_traces.mpr ⟨X,subset_rfl,fun _ _ _ hy _ => hy,rfl⟩
  constructor
  · rintro ⟨⟨u,hu,pos⟩,one⟩
    obtain ⟨Y,sub,_,rfl⟩ := mem_traces.mp hu
    refine ⟨(show Y.Nonempty from of_decide_eq_true pos).mono sub,?_⟩
    intro Z inc cl ne
    have hit : stamp A X Z ∈ traces G A X := mem_traces.mpr ⟨Z,inc,cl,rfl⟩
    apply Subset.antisymm inc
    by_contra miss
    exact one _ hit (decide_eq_true ne) (decide_eq_true (sdiff_nonempty.mpr miss))
  rintro ⟨ne,one⟩
  refine ⟨⟨_,self,decide_eq_true ne⟩,?_⟩
  intro u hu
  obtain ⟨Y,sub,cl,rfl⟩ := mem_traces.mp hu
  intro pos neg
  have eq := one Y sub cl (of_decide_eq_true pos)
  exact sdiff_nonempty.mp (show (X \ Y).Nonempty from of_decide_eq_true neg)
    (fun _ m => eq ▸ m)

def joinStamp (D : Area n) (l r : Trace n) : Trace n :=
  ((l.1 ∪ r.1) ∩ D,l.2.1 || r.2.1,l.2.2 || r.2.2)

def joinTraces (D I : Area n) (l r : Traces n) : Traces n :=
  ((l ×ˢ r).filter fun p => p.1.1 ∩ I = p.2.1 ∩ I).image fun p => joinStamp D p.1 p.2

theorem mem_joinTraces {D I : Area n} {l r : Traces n} :
    t ∈ joinTraces D I l r ↔
      ∃ u ∈ l, ∃ v ∈ r, u.1 ∩ I = v.1 ∩ I ∧ joinStamp D u v = t := by
  constructor
  · intro m
    obtain ⟨⟨u,v⟩,hit,eq⟩ := mem_image.mp m
    obtain ⟨pair,agree⟩ := mem_filter.mp hit
    exact ⟨u,(mem_product.mp pair).1,v,(mem_product.mp pair).2,agree,eq⟩
  rintro ⟨u,hu,v,hv,agree,eq⟩
  exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,agree⟩,eq⟩

/-- The graph union needs no condition on repeated edges. -/
theorem closed_edgeOr (g : Supported G V) (h : Supported H W) :
    Closed (edgeOr G H) (X ∩ (V ∪ W)) Y ↔
      Closed G (X ∩ V) (Y ∩ V) ∧ Closed H (X ∩ W) (Y ∩ W) := by
  constructor
  · intro cl
    constructor
    · intro x hx y hy e
      obtain ⟨inside,own⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨cl x (mem_inter.mp hx).1 y
        (mem_inter.mpr ⟨inside,mem_union_left _ own⟩) (Bool.or_eq_true_iff.mpr (.inl e)),own⟩
    intro x hx y hy e
    obtain ⟨inside,own⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨cl x (mem_inter.mp hx).1 y
      (mem_inter.mpr ⟨inside,mem_union_right _ own⟩) (Bool.or_eq_true_iff.mpr (.inr e)),own⟩
  rintro ⟨cl,cr⟩ x hx y hy edge
  rw [edgeOr,Bool.or_eq_true] at edge
  rcases edge with e | e
  · obtain ⟨u,v⟩ := g x y e
    exact (mem_inter.mp (cl x (mem_inter.mpr ⟨hx,u⟩) y
      (mem_inter.mpr ⟨(mem_inter.mp hy).1,v⟩) e)).1
  obtain ⟨u,v⟩ := h x y e
  exact (mem_inter.mp (cr x (mem_inter.mpr ⟨hx,u⟩) y
    (mem_inter.mpr ⟨(mem_inter.mp hy).1,v⟩) e)).1

private theorem flag_union (Y Z : Area n) :
    (decide Y.Nonempty || decide Z.Nonempty) = decide (Y ∪ Z).Nonempty := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,union_nonempty]

private theorem join_restrict (av : A ⊆ V) (sub : Y ⊆ V ∪ W) :
    joinStamp A (stamp A (X ∩ V) (Y ∩ V)) (stamp B (X ∩ W) (Y ∩ W)) =
      stamp A (X ∩ (V ∪ W)) Y := by
  have vis : ((Y ∩ V ∩ A) ∪ (Y ∩ W ∩ B)) ∩ A = Y ∩ A := by
    ext x
    have lift : x ∈ A → x ∈ V := fun m => av m
    simp only [mem_inter,mem_union]
    tauto
  have used : (Y ∩ V) ∪ (Y ∩ W) = Y := by
    ext x
    have inside : x ∈ Y → x ∈ V ∨ x ∈ W := fun m => mem_union.mp (sub m)
    simp only [mem_inter,mem_union]
    tauto
  have rest : ((X ∩ V) \ (Y ∩ V)) ∪ ((X ∩ W) \ (Y ∩ W)) = (X ∩ (V ∪ W)) \ Y := by
    ext x
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  simp only [joinStamp,stamp,flag_union,vis,used,rest]

theorem joinTraces_eq (g : Supported G V) (h : Supported H W)
    (av : A ⊆ V) (bw : B ⊆ W) (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B) :
    joinTraces A (A ∩ B) (traces G A (X ∩ V)) (traces H B (X ∩ W)) =
      traces (edgeOr G H) A (X ∩ (V ∪ W)) := by
  ext t
  rw [mem_joinTraces,mem_traces]
  constructor
  · rintro ⟨u,hu,v,hv,agree,rfl⟩
    obtain ⟨Y,ys,cl,rfl⟩ := mem_traces.mp hu
    obtain ⟨Z,zs,cr,rfl⟩ := mem_traces.mp hv
    have same (x) (m : x ∈ V ∩ W) : x ∈ Y ↔ x ∈ Z := by
      have eq := Finset.ext_iff.mp agree x
      simpa only [stamp,mem_inter,left m,right m,and_true] using eq
    have l : (Y ∪ Z) ∩ V = Y := by
      ext x
      rw [mem_inter,mem_union]
      constructor
      · rintro ⟨hy | hz,mv⟩
        · exact hy
        exact (same x (mem_inter.mpr ⟨mv,(mem_inter.mp (zs hz)).2⟩)).mpr hz
      exact fun hy => ⟨.inl hy,(mem_inter.mp (ys hy)).2⟩
    have r : (Y ∪ Z) ∩ W = Z := by
      ext x
      rw [mem_inter,mem_union]
      constructor
      · rintro ⟨hy | hz,mw⟩
        · exact (same x (mem_inter.mpr ⟨(mem_inter.mp (ys hy)).2,mw⟩)).mp hy
        exact hz
      exact fun hz => ⟨.inr hz,(mem_inter.mp (zs hz)).2⟩
    have sub : Y ∪ Z ⊆ X ∩ (V ∪ W) := by
      intro x m
      rcases mem_union.mp m with hy | hz
      · obtain ⟨mx,mv⟩ := mem_inter.mp (ys hy)
        exact mem_inter.mpr ⟨mx,mem_union_left _ mv⟩
      obtain ⟨mx,mw⟩ := mem_inter.mp (zs hz)
      exact mem_inter.mpr ⟨mx,mem_union_right _ mw⟩
    refine ⟨Y ∪ Z,sub,?_,?_⟩
    · rw [closed_edgeOr g h,l,r]
      exact ⟨cl,cr⟩
    rw [← join_restrict (B := B) av (sub.trans inter_subset_right),l,r]
  rintro ⟨Y,sub,cl,rfl⟩
  obtain ⟨l,r⟩ := (closed_edgeOr g h).mp cl
  have inc := sub.trans inter_subset_left
  refine ⟨_,mem_traces.mpr ⟨Y ∩ V,inter_subset_inter inc subset_rfl,l,rfl⟩,
    _,mem_traces.mpr ⟨Y ∩ W,inter_subset_inter inc subset_rfl,r,rfl⟩,?_,
    join_restrict av (sub.trans inter_subset_right)⟩
  ext x
  have a : x ∈ A → x ∈ V := fun m => av m
  have b : x ∈ B → x ∈ W := fun m => bw m
  simp only [stamp,mem_inter]
  tauto

end HasseJump.Frontier.Detour.Select.Colour
