import MathProofs.TomarPencil.UniformLaw

/-! Coordinate an affine column without changing the numbering of its
marked triples or the order of the other three directions. -/
namespace TomarPencil.Uniform
open Finset Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V W X Y : Finset P} {D : Finset (Finset P)} {o x y : P} {l m : L}
  {Q : S.Selection U D o} {R : Finset L}

structure Names {α : Type*} (Y : Finset α) where
  get : Ix → α
  mem : ∀ i, get i ∈ Y
  inj : Function.Injective get

theorem names {α : Type*} {Y : Finset α} (n : Y.card = 3) : Nonempty (Names Y) := by
  let z := (equivFinOfCardEq n).symm
  exact ⟨fun i => (z i).val,fun i => (z i).property,fun i j e => z.injective (Subtype.ext e)⟩

structure Directions (S : T.Skeleton) where
  dir : Col → P
  mem : ∀ c, dir c ∈ S.axisPts
  inj : Function.Injective dir

omit [DecidableEq L] in
theorem directions (a : o ∈ S.axisPts) : ∃ d : Directions S, d.dir 0 = o := by
  obtain ⟨f⟩ := names (show (S.axisPts.erase o).card = 3 by
    rw [card_erase_of_mem a,S.axis_card])
  let g (i : Col) := if i = 0 then o else f.get (modI (i.val-1))
  have mem (i) : g i ∈ S.axisPts := by
    unfold g
    split
    · exact a
    exact (mem_erase.mp (f.mem _)).2
  have inj : Function.Injective g := by
    intro i j e
    unfold g at e
    split_ifs at e with p q q
    · exact p.trans q.symm
    · exact ((mem_erase.mp (f.mem _)).1 e.symm).elim
    · exact ((mem_erase.mp (f.mem _)).1 e).elim
    exact (by decide : ∀ i j : Col, i ≠ 0 → j ≠ 0 →
      modI (i.val-1) = modI (j.val-1) → i = j) i j p q (f.inj e)
  exact ⟨⟨g,mem,inj⟩,rfl⟩

variable {d : Directions S}

omit [DecidableEq L] in
theorem Directions.onto (d : Directions S) (a : x ∈ S.axisPts) : ∃ i, d.dir i = x := by
  have eq : univ.image d.dir = S.axisPts := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => d.mem i) (by
      rw [card_image_of_injective _ d.inj,S.axis_card]; decide)
  obtain ⟨i,_,e⟩ := mem_image.mp (eq.symm ▸ a : x ∈ univ.image d.dir)
  exact ⟨i,e⟩

theorem distinct_dirs {i j : Col} (u : U ∈ S.cols) (a : l ∈ S.bundle U (d.dir i))
    (b : l ∈ S.bundle U (d.dir j)) : i = j :=
  d.inj (singleton_injective (((S.in_bundle u (d.mem i) a).2.2.1).symm.trans
    (S.in_bundle u (d.mem j) b).2.2.1))

theorem line_net (u : U ∈ S.cols) (f : ∀ i, Names (S.bundle U (d.dir i))) :
    ∃ g : Net U, ∀ i x, x ∈ U → x ∈ S.block ((f i).get (g.atCol i x)) := by
  have e (i) (x : P) : ∃ j, x ∈ U → x ∈ S.block ((f i).get j) := by
    by_cases k : x ∈ U
    · obtain ⟨l,⟨m,r⟩,_⟩ := S.through u (d.mem i) k
      obtain ⟨j,rfl⟩ := onto3 (f i).inj (S.bundle_card u (d.mem i)) (f i).mem _ m
      exact ⟨j,fun _ => r⟩
    exact ⟨0,fun h => (k h).elim⟩
  choose g hit using e
  refine ⟨⟨g,?_⟩,hit⟩
  intro i j n x a y b p q
  by_contra ne
  have k := S.join _ (mem_sdiff.mp (S.subset u a)).1 _ (mem_sdiff.mp (S.subset u b)).1 ne
  have eq := k.unique (y₁ := (f i).get (g i x)) (y₂ := (f j).get (g j x))
    ⟨(mem_filter.mp ((f i).mem _)).1,hit _ _ a,by rw [p]; exact hit _ _ b⟩
    ⟨(mem_filter.mp ((f j).mem _)).1,hit _ _ a,by rw [q]; exact hit _ _ b⟩
  exact n (distinct_dirs u ((f i).mem _) (eq.symm ▸ (f j).mem _))

structure Plane (d : Directions S) (U : Finset P) where
  point : Cell → P
  line : Col → Ix → L
  inside : ∀ z, point z ∈ U
  member : ∀ i j, line i j ∈ S.bundle U (d.dir i)
  unique : ∀ i, Function.Injective (line i)
  hit : ∀ i z, point z ∈ S.block (line i (form i z))

theorem plane (u : U ∈ S.cols) (f : Names (S.bundle U (d.dir 0))) :
    ∃ p : Plane d U, p.line 0 = f.get := by
  have ex (i : Col) : ∃ g : Names (S.bundle U (d.dir i)), i = 0 → g.get = f.get := by
    by_cases e : i = 0
    · subst i; exact ⟨f,fun _ => rfl⟩
    exact ⟨(names (S.bundle_card u (d.mem i))).some,fun h => (e h).elim⟩
  choose h zero using ex
  obtain ⟨g,t⟩ := line_net u h
  obtain ⟨r,p,m,k⟩ := g.read (T.nine _ (mem_erase.mp u).2)
  refine ⟨⟨fun z => r (z.1,act p.u z.2),fun i j => (h i).get (p.perm i j),
    fun _ => m _,fun i _ => (h i).mem _,fun i => (h i).inj.comp (p.injective i),?_⟩,zero 0 rfl⟩
  intro i z
  rw [← p.change,← k]
  exact t _ _ (m _)

end TomarPencil.Uniform
