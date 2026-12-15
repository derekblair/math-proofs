import MathProofs.TomarPencil.Normalization

/-! Two disjoint transversals of a 3 by 3 grid determine the third one.
Across these transversals there is a unique way to line up the cells with
pairwise disjoint posts. -/
namespace TomarPencil.Board
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}
variable {p : Fin 3} {x u v : P} {l m n : L} {D E : Finset L}

structure Diagonal (B : Board P L) (p : Fin 3) (D : Finset L) : Prop where
  sub : D ⊆ B.grid p
  size : D.card = 3
  unique : ∀ l ∈ D, ∀ m ∈ D, l ≠ m → Disjoint (B.posts l) (B.posts m)

omit [DecidableEq L] in
theorem Valid.coords (h : B.Valid) (hl : l ∈ B.grid p) :
    ∃ u ∈ B.pool p false, ∃ v ∈ B.pool p true, B.posts l = {u,v} := by
  obtain ⟨k,t⟩ := h.coordinates _ _ hl
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (B.posts l ∩ B.pool p false).card by rw [t]; decide)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.posts l ∩ B.pool p true).card by rw [t]; decide)
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨c,d⟩ := mem_inter.mp hv
  have ne : u ≠ v := by rintro rfl; exact Bool.false_ne_true (h.apart _ _ _ _ _ b d).2
  exact ⟨u,b,v,d,(eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr c))
    (by rw [k]; simp [ne])).symm⟩

omit [DecidableEq L] in
theorem Valid.post_in (h : B.Valid) (hl : l ∈ B.grid p) (hu : u ∈ B.posts l) :
    ∃ b, u ∈ B.pool p b := by
  obtain ⟨a,ha,c,hc,e⟩ := h.coords hl
  rw [e,mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨_,ha⟩
  exact ⟨_,hc⟩

theorem Sieved.diagonal (h : B.Sieved) (hx : x ∈ B.Z) (z : B.deficit p x = 0) :
    B.Diagonal p (B.incident x p) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · simpa only [z,add_zero,degree,incident] using h.degree_eq p _ hx
  intro l hl m hm ne
  obtain ⟨hl,a⟩ := mem_filter.mp hl
  obtain ⟨hm,b⟩ := mem_filter.mp hm
  apply disjoint_left.mpr
  intro u s t
  obtain ⟨_,r⟩ := h.valid.post_in hl s
  exact disjoint_left.mp (h.valid.matching _ _ _ r _ hl _ hm ne s t) a b

omit [DecidableEq L] in
theorem Diagonal.post (d : B.Diagonal p D) (h : B.Valid) {b} (hu : u ∈ B.pool p b) :
    ∃! l, l ∈ D ∧ u ∈ B.posts l := by
  have le (v) (_ : v ∈ B.pool p b) : degree D B.posts v ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    exact Classical.byContradiction fun ne => disjoint_left.mp (d.unique _ (mem_filter.mp hl).1 _
      (mem_filter.mp hm).1 ne) (mem_filter.mp hl).2 (mem_filter.mp hm).2
  have eq : degree D B.posts u = 1 := by
    by_contra n
    have k := sum_lt_sum le ⟨u,hu,lt_of_le_of_ne (le u hu) n⟩
    rw [count_reverse,sum_congr rfl (fun l hl => (h.coordinates _ _ (d.sub hl)).2 b),
      sum_const,sum_const,d.size,h.points] at k
    exact lt_irrefl _ k
  simpa only [degree,card_eq_one_iff_existsUnique,mem_filter] using eq

theorem Diagonal.avoid (d : B.Diagonal p D) (h : B.Valid) (hl : l ∈ B.grid p) (hn : l ∉ D) :
    ∃! m, m ∈ D ∧ Disjoint (B.posts l) (B.posts m) := by
  obtain ⟨u,hu,v,hv,e⟩ := h.coords hl
  obtain ⟨s,⟨hs,a⟩,us⟩ := d.post h hu
  obtain ⟨t,⟨ht,b⟩,ut⟩ := d.post h hv
  have ne : s ≠ t := by
    rintro rfl
    have eq := (h.square _ _ hu _ hv).unique ⟨hl,by simp [e],by simp [e]⟩ ⟨d.sub hs,a,b⟩
    exact hn (eq.symm ▸ hs)
  have z : (D \ {s,t}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset hs (singleton_subset_iff.mpr ht)),d.size]
    simp [ne]
  have eq : D.filter (fun m => Disjoint (B.posts l) (B.posts m)) = D \ {s,t} := by
    ext m
    rw [mem_filter,mem_sdiff,mem_insert,mem_singleton,e,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun ⟨hm,ha,hb⟩ => ⟨hm,by rintro (rfl|rfl) <;> contradiction⟩,
      fun ⟨hm,k⟩ => ⟨hm,fun i => k (Or.inl (us m ⟨hm,i⟩)),fun i => k (Or.inr (ut m ⟨hm,i⟩))⟩⟩
  rw [← eq] at z
  simpa only [card_eq_one_iff_existsUnique,mem_filter] using z

omit [DecidableEq L] in
/-- Each post occurs three times, once opposite each post on the other side. -/
theorem Valid.post_degree (h : B.Valid) {b} (hu : u ∈ B.pool p b) :
    degree (B.grid p) B.posts u = 3 := by
  let S := (B.grid p).filter fun l => u ∈ B.posts l
  have hit (v) (hv : v ∈ B.pool p (!b)) : ∃! l, l ∈ S ∧ v ∈ B.posts l := by
    cases b
    · simpa only [S,mem_filter,and_assoc] using h.square _ _ hu _ hv
    simpa only [S,mem_filter,and_assoc,and_left_comm,and_comm] using h.square _ _ hv _ hu
  have t := sum_hits S B.posts (B.pool p (!b)) 1 hit
    (fun _ hl => (h.coordinates _ _ (mem_filter.mp hl).1).2 _)
  rw [mul_one,h.points] at t
  exact t

theorem complement (h : B.Valid) (d : B.Diagonal p D) (e : B.Diagonal p E)
    (de : Disjoint D E) : B.Diagonal p (B.grid p \ (D ∪ E)) := by
  refine ⟨sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset d.sub e.sub),h.size,card_union_of_disjoint de,
      d.size,e.size]
  intro l hl m hm ne
  apply disjoint_left.mpr
  intro u a b
  obtain ⟨_,hu⟩ := h.post_in (mem_sdiff.mp hl).1 a
  have k := h.post_degree hu
  have t : ((B.grid p \ (D ∪ E)).filter fun i => u ∈ B.posts i).card = 1 := by
    have diff : ((B.grid p \ (D ∪ E)).filter fun i => u ∈ B.posts i) =
        ((B.grid p).filter fun i => u ∈ B.posts i) \ ((D ∪ E).filter fun i => u ∈ B.posts i) := by
      ext i
      simp only [mem_filter,mem_sdiff]; tauto
    rw [diff,filter_union,card_sdiff_of_subset
      (union_subset (filter_subset_filter _ d.sub) (filter_subset_filter _ e.sub)),
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) de)]
    have f (X) (r : B.Diagonal p X) : (X.filter fun i => u ∈ B.posts i).card = 1 :=
      unique_card (by simp only [mem_filter]; exact r.post h hu)
    unfold degree at k
    rw [k,f _ d,f _ e]
  exact ne (card_le_one.mp (le_of_eq t) _ (mem_filter.mpr ⟨hl,a⟩) _ (mem_filter.mpr ⟨hm,b⟩))

omit [DecidableEq L] in
theorem Valid.third_cell (h : B.Valid) (hl : l ∈ B.grid p) (hm : m ∈ B.grid p) :
    ∃ n ∈ B.grid p, Disjoint (B.posts l) (B.posts n) ∧ Disjoint (B.posts m) (B.posts n) := by
  have spare (b) : ∃ u ∈ B.pool p b, u ∉ B.posts l ∧ u ∉ B.posts m := by
    let H := (B.posts l ∩ B.pool p b) ∪ (B.posts m ∩ B.pool p b)
    have lt : H.card < (B.pool p b).card := lt_of_le_of_lt (card_union_le _ _) (by
      rw [(h.coordinates _ _ hl).2 b,(h.coordinates _ _ hm).2 b,h.points]; decide)
    obtain ⟨u,hu,v⟩ := not_subset.mp (fun s => (not_le.mpr lt) (card_le_card s))
    exact ⟨u,hu,fun a => v (mem_union_left _ (mem_inter.mpr ⟨a,hu⟩)),
      fun a => v (mem_union_right _ (mem_inter.mpr ⟨a,hu⟩))⟩
  obtain ⟨u,hu,a,b⟩ := spare false
  obtain ⟨v,hv,c,d⟩ := spare true
  obtain ⟨n,⟨hn,i,j⟩,_⟩ := h.square p _ hu _ hv
  have diff : u ≠ v := by rintro rfl; exact Bool.false_ne_true (h.apart _ _ _ _ _ hu hv).2
  have eq := eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr j))
    (by rw [(h.coordinates _ _ hn).1]; simp [diff])
  exact ⟨n,hn,by rw [← eq]; simp [a,c],by rw [← eq]; simp [b,d]⟩

/-- The third cell is outside both original diagonals. -/
theorem aligned (h : B.Valid) (d : B.Diagonal p D) (e : B.Diagonal p E)
    (de : Disjoint D E) (hl : l ∈ D) :
    ∃ m ∈ E, ∃ n ∈ B.grid p \ (D ∪ E),
      Disjoint (B.posts l) (B.posts m) ∧ Disjoint (B.posts l) (B.posts n) ∧
        Disjoint (B.posts m) (B.posts n) := by
  have nl := disjoint_left.mp de hl
  obtain ⟨m,⟨hm,lm⟩,_⟩ := e.avoid h (d.sub hl) nl
  obtain ⟨n,hn,a,b⟩ := h.third_cell (d.sub hl) (e.sub hm)
  refine ⟨m,hm,n,mem_sdiff.mpr ⟨hn,?_⟩,lm,a,b⟩
  rintro z
  rcases mem_union.mp z with v | v
  · have t := (d.avoid h (e.sub hm) (disjoint_left.mp de.symm hm)).unique ⟨v,b⟩ ⟨hl,lm.symm⟩
    subst n
    have k := (h.coordinates _ _ (d.sub hl)).1
    rw [disjoint_self.mp a] at k
    contradiction
  have t := (e.avoid h (d.sub hl) nl).unique ⟨v,a⟩ ⟨hm,lm⟩
  subst n
  have k := (h.coordinates _ _ (e.sub hm)).1
  rw [disjoint_self.mp b] at k
  contradiction

end TomarPencil.Board
