import MathProofs.TomarPencil.UniformPairs

/-! A candidate transports to six numbered rows and four numbered
lines. Incidence in its completion is reflected in both directions. -/
namespace TomarPencil.Uniform
open Finset Mixed
open TD.Skeleton
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V W X Y : Finset P} {D : Finset (Finset P)} {o x y : P} {l m : L}
  {Q : S.Selection U D o} {R : Finset L}

namespace Model
variable (M : Model S) {r s : Row} {c b : Col} {i j : Line}

def pre (R : Finset L) := univ.filter fun x => M.row x ∈ R

theorem mem_pre : r ∈ M.pre R ↔ M.row r ∈ R := by simp [pre]

theorem pre_image (a : R ⊆ T.rows) : (M.pre R).image M.row = R := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ t => M.mem_pre.mp t)) ?_
  intro y i
  have h := a i
  rw [← M.covers] at h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨x,M.mem_pre.mpr i,rfl⟩

theorem get_lines (a : R ∈ S.candidates) (c : Col) : ∃ i, M.block c i ∈ S.complete R := by
  obtain ⟨x,k,l,w,g⟩ := S.one_per_column a (M.C.mem c)
  obtain ⟨d,rfl⟩ := M.dir.onto k
  obtain ⟨j,rfl⟩ := onto3 ((M.plane c).unique d) (S.bundle_card (M.C.mem c) k)
    ((M.plane c).member d) l g
  exact ⟨(d,j),w⟩

theorem split (a : R ∈ S.candidates) (t : M.block c i ∈ S.complete R)
    (w : M.block b j ∈ S.complete R) (n : c ≠ b) : i.1 ≠ j.1 :=
  fun e => S.split_axis a (M.C.mem c) (M.C.mem b) (fun p => n (M.C.inj p))
    (M.dir.mem _) (M.dir.mem _) t (M.bundle _ _) w (M.bundle _ _) (congrArg _ e)

theorem unique_line (a : R ∈ S.candidates) {f : Col → Line}
    (k : ∀ c, M.block c (f c) ∈ S.complete R) (w : M.block c i ∈ S.complete R) :
    f c = i := by
  let g (c) := (f c).1
  have inj : Function.Injective g := by
    intro u v e
    by_contra n
    exact M.split a (k u) (k v) n e
  have all : univ.image g = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injective _ inj])
  obtain ⟨u,_,e⟩ := mem_image.mp (show i.1 ∈ univ.image g by rw [all]; exact mem_univ _)
  have p : u = c := by
    by_contra n
    exact M.split a (k u) w n e
  subst u
  have t : M.block c (f c) = M.block c i := by
    by_contra n
    have x : M.dir.dir (f c).1 ∈ S.block (M.block c (f c)) :=
      (mem_filter.mp (M.bundle c (f c))).2.2.1
    rw [show (f c).1 = i.1 from e] at x
    exact disjoint_left.mp (S.apart_complete a (k c) w n) x (mem_filter.mp (M.bundle c i)).2.2.1
  change (M.plane c).line (f c).1 (f c).2 = (M.plane c).line i.1 i.2 at t
  rw [show (f c).1 = i.1 from e] at t
  exact Prod.ext e ((M.plane c).unique i.1 t)

theorem spread (a : R ∈ S.candidates) :
    ∃ s, Valid M.B M.E s ∧ (∀ x, x ∈ s.rows ↔ M.row x ∈ S.complete R) ∧
      ∀ c i, s.lines c = i ↔ M.block c i ∈ S.complete R := by
  choose f k using M.get_lines a
  have r (x) : x ∈ M.pre R ↔ M.row x ∈ S.complete R :=
    M.mem_pre.trans ⟨fun u => mem_union_left _ u,fun t => complete_row t (M.mem x)⟩
  have p (x) (u : x ∈ M.pre R) (y) (v : y ∈ M.pre R) (n : x ≠ y) :
      apart M.B M.E x y := M.target_rows.mp ((mem_filter.mp a).2.2
    (TD.pair_iff.mpr ⟨(r x).mp u,(r y).mp v,fun e => n (M.injective e)⟩))
  have card := congrArg Finset.card (M.pre_image (S.row_set a).1)
  rw [card_image_of_injective _ M.injective,(S.row_set a).2] at card
  refine ⟨⟨M.pre R,f⟩,⟨⟨card,fun x u y v n => (p x u y v n).2,?_,?_⟩,?_⟩,r,?_⟩
  · intro b c t
    by_contra n
    exact M.split a (k b) (k c) n t
  · intro x u c
    have n : M.row x ≠ M.block c (f c) := fun e =>
      (S.in_bundle (M.C.mem c) (M.dir.mem _) (M.bundle c (f c))).2.1 (e ▸ M.mem x)
    exact M.target_mixed.mp ((mem_filter.mp a).2.2 (TD.pair_iff.mpr ⟨(r x).mp u,k c,n⟩))
  · intro x u y v e
    by_contra n
    exact (p x u y v n).1 e
  intro c i
  exact ⟨fun e => e ▸ k c,M.unique_line a k⟩

end Model
end TomarPencil.Uniform
