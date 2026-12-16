import MathProofs.TomarPencil.Radials

/-! Classify the other packet at each outside point of a grid line. -/
namespace TomarPencil
open Finset

theorem count_fibers {P I F : Type*} [Fintype I] [DecidableEq P]
    (s : Finset P) (f : P → F) (g : I → F) (h : Function.Injective g)
    (r : P → Prop) [DecidablePred r] (e : ∀ x, r x ↔ ∃ i, f x = g i)
    (u : ∀ i, ∃! x, x ∈ s ∧ f x = g i) : (s.filter r).card = Fintype.card I := by
  choose v hv using fun i => (u i).exists
  have inj : Function.Injective v := fun i j he =>
    h (((hv i).2.symm.trans (congrArg f he)).trans (hv j).2)
  have k : s.filter r = univ.image v := by
    ext x
    rw [mem_filter,e,mem_image]
    constructor
    · rintro ⟨hx,i,hi⟩
      exact ⟨i,mem_univ _,(u i).unique (hv i) ⟨hx,hi⟩⟩
    rintro ⟨i,_,rfl⟩
    exact ⟨(hv i).1,i,(hv i).2⟩
  rw [k,card_image_of_injective _ inj,card_univ]

theorem three_indices {p q r : Fin 3} (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    (univ : Finset (Fin 3)) = {p,q,r} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [a,b,c]

namespace Pencil
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) {x y : P} {l d : L} {p q r : Fin 3}

theorem radial_through (x : P) : ∃ d ∈ A.pencil D.o, x ∈ A.pts d := by
  by_cases h : D.o = x
  · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (A.pencil D.o).card by
      rw [A.pencil_in D.centre_mem]; decide)
    exact ⟨d,hd,h ▸ (A.mem_pencil.mp hd).2⟩
  obtain ⟨d,⟨hd,a,b⟩,_⟩ := A.join _ D.centre_mem x h
  exact ⟨d,A.mem_pencil.mpr ⟨hd,a⟩,b⟩

noncomputable def ray (x) := (D.radial_through x).choose
noncomputable def tag (x) := D.mark (D.ray x)
theorem ray_mem (x) : D.ray x ∈ A.pencil D.o := (D.radial_through x).choose_spec.1
theorem ray_on (x) : x ∈ A.pts (D.ray x) := (D.radial_through x).choose_spec.2
theorem ray_row (x) : D.ray x ∈ A.pencil x :=
  A.mem_pencil.mpr ⟨(A.mem_pencil.mp (D.ray_mem x)).1,D.ray_on x⟩

theorem ray_profile [DecidableEq L] (h : x ∉ A.K) :
    ((D.tag x).card = 0 ∧ D.pairCount x = 1) ∨
    ((D.tag x).card = 1 ∧ D.pairCount x = 3) ∨
    ((D.tag x).card = 2 ∧ D.pairCount x = 2) := by
  unfold tag
  rw [D.mark_size]
  exact D.row_profile h (D.ray_row x) (A.mem_pencil.mp (D.ray_mem x)).2

noncomputable def singles (l) := (A.pts l \ A.K).filter fun x => (D.tag x).card = 1
noncomputable def doubles (l) (r) :=
  (A.pts l \ A.K).filter fun x => ∃ b, D.tag x = side r b

variable [DecidableEq L]

theorem tag_iff (hx : x ∉ A.K) (hd : d ∈ A.pencil D.o) (hp : 0 < (D.mark d).card) :
    D.tag x = D.mark d ↔ x ∈ A.pts d := by
  constructor
  · intro e
    rw [D.mark_unique hd (D.ray_mem x) e.symm hp]
    exact D.ray_on _
  intro h
  have a := A.join D.o D.centre_mem x (by rintro rfl; exact hx D.centre_mem)
  exact congrArg D.mark (a.unique ⟨(A.mem_pencil.mp (D.ray_mem x)).1,
    (A.mem_pencil.mp (D.ray_mem x)).2,D.ray_on _⟩
    ⟨(A.mem_pencil.mp hd).1,(A.mem_pencil.mp hd).2,h⟩)

theorem singles_count (hl : l ∈ D.packet p) : (D.singles l).card = 4 := by
  refine count_fibers _ D.tag (fun i : Fin 4 => ({i} : Finset (Fin 4)))
    (fun _ _ h => singleton_injective h) _ (fun _ => card_eq_one) ?_
  intro i
  obtain ⟨d,hd,hm⟩ := D.singleton_exists i
  have e (x) (hx : x ∉ A.K) : D.tag x = {i} ↔ x ∈ A.pts d := by
    rw [← hm,D.tag_iff hx hd (by rw [hm,card_singleton]; decide)]
  obtain ⟨x,⟨h,a⟩,u⟩ := D.all_cell_rows hd hm hl
  obtain ⟨hx,hk⟩ := mem_sdiff.mp h
  refine ⟨x,⟨mem_sdiff.mpr ⟨(mem_filter.mp a).2,hk⟩,(e x hk).mpr hx⟩,?_⟩
  rintro y ⟨hy,t⟩
  obtain ⟨hy,hk⟩ := mem_sdiff.mp hy
  exact u y ⟨mem_sdiff.mpr ⟨(e _ hk).mp t,hk⟩,mem_filter.mpr ⟨hl,hy⟩⟩

theorem doubles_count (hl : l ∈ D.packet p) (ne : p ≠ r) : (D.doubles l r).card = 2 := by
  refine count_fibers _ D.tag (side r) (fun _ _ h => (side_injective _ _ _ _ h).2)
    _ (fun _ => Iff.rfl) ?_
  intro b
  obtain ⟨d,hd,_,hm⟩ := D.group_line r b
  have e (x) : x ∈ A.pts l \ A.K ∧ D.tag x = side r b ↔ x ∈ A.pts l \ A.K ∧ x ∈ A.pts d := by
    apply and_congr_right
    intro hx
    rw [← hm,D.tag_iff (mem_sdiff.mp hx).2 hd (by rw [hm,side_size]; decide)]
  simp_rw [e]
  exact D.other_radial hl hd hm ne


omit [DecidableEq L] in
theorem total_three (x : P) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    (D.cells x p).card + (D.cells x q).card + (D.cells x r).card = D.pairCount x := by
  rw [← D.cells_total,three_indices a b c,sum_insert (by simp [a,b]),
    sum_insert (by simp [c]),sum_singleton,add_assoc]

theorem at_most_two (hx : x ∉ A.K) (p) : (D.cells x p).card ≤ 2 := by
  have h : (D.cells x p).card ≤ D.pairCount x := by
    rw [← D.cells_total]
    exact single_le_sum (f := fun q => (D.cells x q).card) (fun _ _ => Nat.zero_le _) (mem_univ p)
  rcases D.ray_profile hx with t | ⟨t,_⟩ | t
  · omega
  · obtain ⟨i,hi⟩ := card_eq_one.mp t
    rw [D.one_cell hx (D.ray_mem x) (D.ray_row x) hi]; decide
  · omega

theorem partner_label (hx : x ∉ A.K) (hp : (D.cells x p).card = 2) :
    ∃ r b, p ≠ r ∧ D.tag x = side r b := by
  have h : (D.cells x p).card ≤ D.pairCount x := by
    rw [← D.cells_total]
    exact single_le_sum (f := fun q => (D.cells x q).card) (fun _ _ => Nat.zero_le _) (mem_univ p)
  rcases D.ray_profile hx with t | ⟨t,_⟩ | ⟨t,_⟩
  · omega
  · obtain ⟨i,hi⟩ := card_eq_one.mp t
    rw [D.one_cell hx (D.ray_mem x) (D.ray_row x) hi] at hp; contradiction
  obtain ⟨r,b,e⟩ := side_exhaust t
  refine ⟨r,b,?_,e⟩
  rintro rfl
  have := D.misses_own (D.ray_mem x) e hx (D.ray_on x)
  omega

noncomputable def partners (l) (p r) :=
  (D.doubles l r).filter fun x => (D.cells x p).card = 2

theorem outside_count (hl : l ∈ D.packet p) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r)
    (hx : x ∈ A.pts l \ A.K) :
    (D.cells x q).card + (if x ∈ D.partners l p r then 1 else 0) =
      (if x ∈ D.singles l then 1 else 0) + (if x ∈ D.doubles l r then 1 else 0) := by
  have pos := card_pos.mpr (show (D.cells x p).Nonempty from
    ⟨l,mem_filter.mpr ⟨hl,(mem_sdiff.mp hx).1⟩⟩)
  have hk := (mem_sdiff.mp hx).2
  have h := D.total_three x a b c
  have ds (hn : (D.tag x).card ≠ 2) : ¬ ∃ d, D.tag x = side r d := by
    rintro ⟨d,e⟩
    exact hn (by rw [e,side_size])
  simp only [partners,doubles,singles,mem_filter,hx,true_and]
  rcases D.ray_profile hk with ⟨hs,n⟩ | ⟨hs,_⟩ | ⟨hs,n⟩
  · have u : (D.cells x q).card = 0 := by omega
    simp [ds (by omega),hs,u]
  · obtain ⟨i,hi⟩ := card_eq_one.mp hs
    simp [ds (by omega),hs,D.one_cell hk (D.ray_mem x) (D.ray_row x) hi]
  obtain ⟨s,d,e⟩ := side_exhaust hs
  have m := D.misses_own (D.ray_mem x) e hk (D.ray_on x)
  have t := mem_univ s
  rw [three_indices a b c,mem_insert,mem_insert,mem_singleton] at t
  rcases t with rfl | rfl | rfl
  · omega
  · have k : ¬ ∃ f, D.tag x = side r f := by
      rintro ⟨f,u⟩
      exact c (side_injective _ _ _ _ (e.symm.trans u)).1
    simp [k,m,hs]
  · have k : ∃ f, D.tag x = side s f := ⟨d,e⟩
    simp [k,hs]; split <;> omega

end Pencil
end TomarPencil
