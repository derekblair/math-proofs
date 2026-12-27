import MathProofs.HasseJump.ExtremaTable

/-! # Disjoint child palettes -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K]
  {A B : Finset V} {c d : V → K} {L R : Arcs V}

omit [DecidableEq V] in
theorem pins_eq (eq : ∀ x ∈ A, c x = d x) : pins A c = pins A d := by
  have e : A.image c = A.image d := by
    ext i
    simp only [mem_image]
    exact exists_congr fun x => and_congr_right fun hx => by rw [eq x hx]
  unfold pins
  rw [e]

theorem total_eq [Nonempty V] [Fintype V]
    (eq : ∀ x ∈ A, c x = d x) (E : Arcs V) : total A c E = total A d E := by
  have e : group A c = group A d := by
    funext i
    exact filter_congr fun x hx => by rw [eq x hx]
  funext k
  unfold total
  apply congrArg (integral A)
  funext f
  have hw : witness A c f = witness A d f := by
    funext i
    rw [witness,witness,e]
  have hu : unused A c (tied E f) f = unused A d (tied E f) f := by
    funext i
    rw [unused,unused,e]
  have hv : view A c (tied E f) f = view A d (tied E f) f := by
    rw [view,view,pins_eq eq,hw,hu]
  rw [entry,entry,hv]

theorem pins_union (A B : Finset V) (c : V → K) :
    pins (A ∪ B) c = pins A c ∪ pins B c := by
  ext i
  simp only [pins,mem_product,mem_univ,and_true,image_union,mem_union]

structure Separate (A B : Finset V) (c : V → K) : Prop where
  vertices : Disjoint A B
  colors : Disjoint (pins A c) (pins B c)

theorem Separate.swap (h : Separate A B c) : Separate B A c :=
  ⟨h.vertices.symm,h.colors.symm⟩

theorem Separate.group_eq (h : Separate A B c) {i : Pin K} (hi : i ∈ pins A c) :
    group (A ∪ B) c i.1 = group A c i.1 := by
  ext x
  simp only [group,mem_filter,mem_union]
  constructor
  · rintro ⟨a|b,e⟩
    · exact ⟨a,e⟩
    · exact (disjoint_left.mp h.colors hi (present.mpr ⟨x,mem_filter.mpr ⟨b,e⟩⟩)).elim
  · exact fun t => ⟨.inl t.1,t.2⟩

variable [Fintype V]

theorem apart_nil (sep : Disjoint A B) (l : endsOf L ⊆ A) (r : endsOf R ⊆ B) :
    Apart [] L R := by
  have diff := disjoint_left.mp (sep.mono l r)
  exact ⟨fun _ _ e => Bool.eq_false_iff.mpr fun t =>
    diff (arcsOf_true e).1 (arcsOf_true t).1,fun _ a b => (diff a b).elim⟩

theorem good_union (apart : Apart [] L R) (f : V → ℕ) :
    Good (unionR L R) f ↔ Good L f ∧ Good R f := by
  rw [good_iff,good_iff,good_iff,legal_union List.nodup_nil apart]
  exact and_congr_right fun _ => and_iff_left rfl

theorem vacant_union (sep : Disjoint A B) (r : endsOf R ⊆ B) {x : V} (hx : x ∈ A)
    (f : V → ℕ) (o : Bool) :
    Vacant (tied (unionR L R) f) o x ↔ Vacant (tied L f) o x := by
  have ne (y) : R x y = false :=
    Bool.eq_false_iff.mpr fun e => disjoint_left.mp sep hx (r (arcsOf_true e).1)
  have en (y) : R y x = false :=
    Bool.eq_false_iff.mpr fun e => disjoint_left.mp sep hx (r (arcsOf_true e).2)
  simp only [Vacant,tied,unionR,ne,en,Bool.or_false]

variable [Nonempty V]

theorem slot_side (h : Separate A B c) (r : endsOf R ⊆ B)
    {i : Pin K} (hi : i ∈ pins A c) {f g : V → ℕ} (u : Same A f g) :
    unused (A ∪ B) c (tied (unionR L R) f) f i ↔
      (view A c (tied L f) g).2 i := by
  rw [view_slot hi,unused,unused,h.group_eq hi]
  exact ready_same (within _ _ _) u (fun _ hx =>
    vacant_union h.vertices r (within _ _ _ hx) f _)

def fuse (X Y : Finset (Pin K)) (s t : View K) (z : Pin K → ℕ) : View K :=
  norm (X ∪ Y) z fun i => s.2 i ∨ t.2 i

theorem fuse_view (h : Separate A B c) (l : endsOf L ⊆ A) (r : endsOf R ⊆ B)
    {f g m : V → ℕ} (u : Same A f g) (v : Same B f m)
    {p : Pin K → V} (pl : ∀ i ∈ pins A c, p i = witness A c g i)
    (pr : ∀ i ∈ pins B c, p i = witness B c m i)
    {z : Pin K → ℕ} (w : Same (pins A c ∪ pins B c) (f ∘ p) z) :
    view (A ∪ B) c (tied (unionR L R) f) f =
      fuse (pins A c) (pins B c) (view A c (tied L g) g) (view B c (tied R m) m) z := by
  have hit (i) (hi : i ∈ pins A c ∪ pins B c) :
      Best (group (A ∪ B) c i.1) i.2 f (p i) := by
    rcases mem_union.mp hi with a|b
    · rw [pl _ a,h.group_eq a]
      exact (best_same (within _ _ _) u).mpr (witness_best a g)
    · rw [pr _ b,union_comm A B,h.swap.group_eq b]
      exact (best_same (within _ _ _) v).mpr (witness_best b m)
  have eq (i) (hi : i ∈ pins A c ∪ pins B c) :
      f (witness (A ∪ B) c f i) = f (p i) :=
    (witness_best (by rw [pins_union]; exact hi) f).eq (hit i hi)
  rw [view,pins_union,fuse]
  apply norm_eq
  · intro i hi j hj
    simp only [Function.comp_apply,eq i hi,eq j hj]
    exact w i hi j hj
  · intro i hi
    rcases mem_union.mp hi with a|b
    · have bad : ¬ (view B c (tied R m) m).2 i :=
        fun t => disjoint_left.mp h.colors a t.1
      rw [or_iff_left bad,← tied_local l u]
      exact slot_side h r a u
    · have bad : ¬ (view A c (tied L g) g).2 i :=
        fun t => disjoint_left.mp h.colors t.1 b
      have flip : unionR L R = unionR R L := by funext x y; exact Bool.or_comm _ _
      rw [or_iff_right bad,← tied_local r v,union_comm A B,flip]
      exact slot_side h.swap l b v

end
end HasseJump.Extrema
