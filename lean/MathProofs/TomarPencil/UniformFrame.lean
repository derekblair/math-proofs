import MathProofs.TomarPencil.UniformGrid

/-! The prescribed triples are distinct even in the common column.
Use them as the vertical lines in each of four coordinate planes. -/
namespace TomarPencil.Uniform
open Finset Mixed
open TD.Skeleton
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V W X Y : Finset P} {D : Finset (Finset P)} {o x y : P} {l m : L}
  {Q : S.Selection U D o} {R : Finset L}

theorem outside_mark (Q : S.Selection U D o) (i : x ∈ U) (j : x ∈ Q.marks) : x ∉ Q.I := by
  have f := (Q.marked Q.quad.u i).mp j
  obtain ⟨l,t⟩ := card_pos.mp (show 0 < (T.fiber Q.rows x).card by change 0 < T.freq Q.rows x; rw [f]; decide)
  obtain ⟨a,b⟩ := mem_filter.mp t
  exact (mem_sdiff.mp (Q.common_out a i b)).2

theorem common_mark (Q : S.Selection U D o) (a : x ∈ U) {i j : Ix}
    (b : x ∈ mark Q 0 i) (c : x ∈ mark Q 0 j) : i = j := by
  have e : mark Q 0 0 = Q.I := by simp [mark,labels,Selection.markAt]
  have f : mark Q 0 1 = Q.marks := by simp [mark,labels,Selection.front,Selection.rot]
  have g : mark Q 0 2 = Q.rev.marks := by
    simp (config := { decide := true }) [mark,labels,Selection.back,Selection.rot]
  have k (b : x ∈ Q.marks) (c : x ∈ Q.rev.marks) : False := by
    have w := Q.common_freq (mem_sdiff.mpr ⟨a,outside_mark Q a b⟩)
    rw [(Q.marked Q.quad.u a).mp b,(Q.rev.marked Q.quad.u a).mp c] at w
    contradiction
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    simp only [e,f,g] at b c
  · rfl
  · exact (outside_mark Q a c b).elim
  · exact (outside_mark Q.rev a c b).elim
  · exact (outside_mark Q a b c).elim
  · rfl
  · exact (k b c).elim
  · exact (outside_mark Q.rev a b c).elim
  · exact (k c b).elim
  rfl

theorem mark_index {c : Col} {i j : Ix} (a : x ∈ (columns Q).col c)
    (b : x ∈ mark Q c i) (t : x ∈ mark Q c j) : i = j := by
  by_cases z : c = 0
  · subst c; exact common_mark Q a b t
  simp only [mark,ite_eq_right z] at b t
  have v := mem_erase.mp ((columns Q).mem c)
  have n : (columns Q).col c ≠ U := fun k => z ((columns Q).inj (a₂ := 0) k)
  by_contra w
  exact disjoint_left.mp ((Q.parts.parts _ (Q.mark_mem i) _ (Q.mark_mem j)
    (mt (fun e => Q.mark_inj e) w)).2 _ v.2 v.1 n)
    (mem_inter.mpr ⟨a,b⟩) (mem_inter.mpr ⟨a,t⟩)

theorem vertical (h : AllAligned S U D o) (Q : S.Selection U D o) (c : Col) (i : Ix) :
    ∃ l ∈ S.bundle ((columns Q).col c) o,
      (columns Q).col c ∩ S.block l = (columns Q).col c ∩ mark Q c i := by
  have s : Nonempty (T.Subarray S.extra (mark Q c i)) ∧
      (∀ V ∈ S.cols, S.Straight (mark Q c i) V o) := by
    unfold mark
    split
    · exact small h Q _
    exact ⟨Q.parts.small _ (Q.mark_mem _),Q.lines _ (Q.mark_mem _)⟩
  obtain ⟨⟨A⟩,t⟩ := s
  have v := (columns Q).mem c
  obtain ⟨a,l,k,r⟩ := t _ v
  refine ⟨l,k,(eq_of_subset_of_card_le (subset_inter inter_subset_left
    ((full_iff A v a k).mp r)) ?_).symm⟩
  rw [inter_comm,(S.in_bundle v a k).2.2.2.2,A.three _ (mem_erase.mp v).2 (mem_erase.mp v).1]

variable {d : Directions S}

structure Frame (Q : S.Selection U D o) (d : Directions S) where
  chart : ∀ c, Plane d ((columns Q).col c)
  aligned : ∀ c i, (columns Q).col c ∩ S.block ((chart c).line 0 i) =
    (columns Q).col c ∩ mark Q c i

theorem frame (h : AllAligned S U D o) (Q : S.Selection U D o)
    (z : d.dir 0 = o) : Nonempty (Frame Q d) := by
  subst o
  choose f g eq using vertical h Q
  have inj (c) : Function.Injective (f c) := by
    intro i j e
    have v := (columns Q).mem c
    obtain ⟨x,b⟩ := card_pos.mp (show 0 < (S.block (f c i) ∩ (columns Q).col c).card by
      rw [(S.in_bundle v (d.mem 0) (g c i)).2.2.2.2]; decide)
    rw [inter_comm] at b
    have p := b
    rw [eq] at p
    rw [e,eq] at b
    exact mark_index (mem_inter.mp p).1 (mem_inter.mp p).2 (mem_inter.mp b).2
  choose p k using fun c => plane ((columns Q).mem c) (d := d) ⟨f c,g c,inj c⟩
  exact ⟨p,fun c i => by rw [k]; exact eq c i⟩

theorem Plane.injective (p : Plane d U) (u : U ∈ S.cols) : Function.Injective p.point := by
  intro x y e
  have eq (i) : form i x = form i y := p.unique i ((S.through u (d.mem i) (p.inside x)).unique
    ⟨p.member _ _,p.hit i x⟩ ⟨p.member _ _,e.symm ▸ p.hit i y⟩)
  exact Prod.ext (eq 0) (eq 1)

theorem Plane.onto (p : Plane d U) (u : U ∈ S.cols) (k : x ∈ U) : ∃ z, p.point z = x := by
  have eq : univ.image p.point = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => p.inside i) (by
      rw [card_image_of_injective _ (p.injective u),T.nine _ (mem_erase.mp u).2]; decide)
  obtain ⟨i,_,e⟩ := mem_image.mp (eq.symm ▸ k : x ∈ univ.image p.point)
  exact ⟨i,e⟩

end TomarPencil.Uniform
