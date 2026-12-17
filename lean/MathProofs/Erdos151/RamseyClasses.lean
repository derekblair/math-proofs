import MathProofs.Erdos151.RamseyPartnerTests

/-! Label classes. The residual vertices carrying one fixed set of
marks form a class. Adjacent vertices lie in classes with disjoint
labels, so the edges of the residual graph split into the numbers of
edges between two classes. This part records the identities between
those numbers and the sums `links` and `mass`. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-- The residual vertices whose label is exactly `c`. -/
def Frozen.cls (L : Fin 34 → Finset (Fin 6)) (c : Finset (Fin 6)) : Finset (Fin 34) :=
  univ.filter fun x => L x = c

/-- The residual vertices whose label is contained in `K`. -/
def Frozen.inside (L : Fin 34 → Finset (Fin 6)) (K : Finset (Fin 6)) : Finset (Fin 34) :=
  univ.filter fun x => L x ⊆ K

theorem Frozen.mem_cls {x : Fin 34} {c : Finset (Fin 6)} : x ∈ cls L c ↔ L x = c := by
  simp [cls]

theorem Frozen.mem_inside {x : Fin 34} {K : Finset (Fin 6)} : x ∈ inside L K ↔ L x ⊆ K := by
  simp [inside]

theorem Frozen.cls_disjoint {c d : Finset (Fin 6)} (h : c ≠ d) : Disjoint (cls L c) (cls L d) := by
  apply disjoint_left.mpr
  intro x p q
  exact h ((mem_cls.mp p).symm.trans (mem_cls.mp q))

theorem Frozen.cls_pairwise (T : Finset (Finset (Fin 6))) :
    (↑T : Set (Finset (Fin 6))).PairwiseDisjoint (cls L) :=
  fun _ _ _ _ h => cls_disjoint h

theorem Frozen.blank_cls : blank L = cls L ∅ := by
  ext; simp [blank, mem_cls]

theorem Frozen.group_cls (a : Fin 6) : group L a = cls L {a} := by
  ext; simp [group, mem_cls]

/-- Every vertex carries one of the labels in `T`. -/
theorem Frozen.cls_biUnion (T : Finset (Finset (Fin 6))) (h : ∀ x, L x ∈ T) :
    T.biUnion (cls L) = univ := by
  ext x
  constructor
  · intro _
    exact mem_univ x
  · intro _
    exact mem_biUnion.mpr ⟨L x, h x, mem_cls.mpr rfl⟩

theorem Frozen.inside_biUnion (T : Finset (Finset (Fin 6))) (h : ∀ x, L x ∈ T)
    (K : Finset (Fin 6)) : inside L K = (T.filter (· ⊆ K)).biUnion (cls L) := by
  ext x
  rw [mem_inside, mem_biUnion]
  constructor
  · intro s
    exact ⟨L x, mem_filter.mpr ⟨h x, s⟩, mem_cls.mpr rfl⟩
  · intro ⟨c, m, p⟩
    exact (mem_cls.mp p) ▸ (mem_filter.mp m).2

/-- The degree sum over a union of classes is the sum of `links` over
all ordered pairs of labels. -/
theorem Frozen.mass_classes (T : Finset (Finset (Fin 6))) :
    mass A (T.biUnion (cls L)) = ∑ c ∈ T, ∑ d ∈ T, links A (cls L c) (cls L d) := by
  have flip (c : Finset (Fin 6)) :
      (∑ d ∈ T, links A (cls L d) (cls L c)) = ∑ d ∈ T, links A (cls L c) (cls L d) :=
    sum_congr rfl fun d _ => links_flip A (cls L d) (cls L c)
  rw [← links_self A (T.biUnion (cls L)), links_groups (cls_pairwise (L := L) T)]
  refine sum_congr rfl fun c _ => ?_
  rw [links_flip A (cls L c) (T.biUnion (cls L)), links_groups (cls_pairwise (L := L) T), flip]

/-- The degree sum over a union of classes indexed by positions. -/
theorem Frozen.mass_classes_fun {n : ℕ} (lab : Fin n → Finset (Fin 6)) (hl : Function.Injective lab)
    (T : Finset (Fin n)) :
    mass A (T.biUnion fun i => cls L (lab i)) =
      ∑ i ∈ T, ∑ j ∈ T, links A (cls L (lab i)) (cls L (lab j)) := by
  have hd : (↑T : Set (Fin n)).PairwiseDisjoint (fun i => cls L (lab i)) :=
    fun _ _ _ _ h => cls_disjoint (hl.ne h)
  rw [← links_self A _, links_groups hd]
  refine sum_congr rfl fun i _ => ?_
  rw [links_flip A (cls L (lab i)) _, links_groups hd,
    sum_congr rfl (fun j _ => links_flip A (cls L (lab j)) (cls L (lab i)))]

/-- The edges from a union of classes to one class, by label. -/
theorem Frozen.links_classes (T : Finset (Finset (Fin 6))) (c : Finset (Fin 6)) :
    links A (T.biUnion (cls L)) (cls L c) = ∑ d ∈ T, links A (cls L d) (cls L c) :=
  links_groups (cls_pairwise (L := L) T)

/-- The degree sum at a class is bounded by the label cap. -/
theorem Frozen.Rows.cls_degree (h : Rows A L) {x : Fin 34} {c : Finset (Fin 6)}
    (m : x ∈ cls L c) : (neighborsIn A univ x).card ≤ (if c = ∅ then 8 else 9 - c.card) := by
  have d := h.degree x
  have t := h.thin.deg (mem_univ x)
  rw [mem_cls.mp m] at d
  split
  · omega
  · omega

theorem Frozen.Rows.cls_links (h : Rows A L) (c : Finset (Fin 6)) :
    links A (cls L c) univ ≤ (cls L c).card * (if c = ∅ then 8 else 9 - c.card) := by
  unfold links
  calc
    ∑ x ∈ cls L c, (neighborsIn A univ x).card ≤
        ∑ _x ∈ cls L c, (if c = ∅ then 8 else 9 - c.card) :=
      sum_le_sum fun x m => h.cls_degree m
    _ = (cls L c).card * (if c = ∅ then 8 else 9 - c.card) := by rw [sum_const, smul_eq_mul]

/-- A double raises the edge count between its two private groups by one. -/
theorem Frozen.Rows.pair_floor (h : Rows A L) {a b : Fin 6} (ne : a ≠ b) {z : Fin 34}
    (ez : L z = {a,b}) :
    (group L a).card + (group L b).card ≤ 4 + links A (group L a) (group L b) := by
  let T := (group L a).filter fun x => (neighborsIn A (group L b) x).card = 0
  have sub : T ⊆ group L a := filter_subset _ _
  have dis := (groups_disjoint (L := L) ne).mono_left sub
  have ga {x} (p : x ∈ group L a) : a ∈ L x := by
    rw [(mem_filter.mp p).2]; exact mem_singleton_self _
  have gb {x} (p : x ∈ group L b) : b ∈ L x := by
    rw [(mem_filter.mp p).2]; exact mem_singleton_self _
  have za {x} (ax : a ∈ L x) (e : A.Adj z x) : False :=
    disjoint_left.mp (h.apart z x e) (ez.symm.subset (mem_insert_self a {b})) ax
  have zb {x} (bx : b ∈ L x) (e : A.Adj z x) : False :=
    disjoint_left.mp (h.apart z x e) (ez.symm.subset (mem_insert_of_mem (mem_singleton_self b))) bx
  have ind : Independent A (T ∪ group L b ∪ {z}) := by
    have free {x y} (u : x ∈ T) (v : y ∈ group L b) (e : A.Adj x y) : False :=
      (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp u).2))
        ⟨y,mem_neighbors.mpr ⟨v,e⟩⟩
    intro x y u v e
    rcases mem_union.mp u with i|hx <;> rcases mem_union.mp v with j|hy
    · rcases mem_union.mp i with p|p <;> rcases mem_union.mp j with q|q
      · exact (h.private_part a).2 (sub p) (sub q) e
      · exact free p q e
      · exact free q p e.symm
      · exact (h.private_part b).2 p q e
    · obtain ⟨rfl⟩ := mem_singleton.mp hy
      rcases mem_union.mp i with p|p
      · exact za (ga (sub p)) e.symm
      · exact zb (gb p) e.symm
    · obtain ⟨rfl⟩ := mem_singleton.mp hx
      rcases mem_union.mp j with p|p
      · exact za (ga (sub p)) e
      · exact zb (gb p) e
    · exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  have t := h.pair_bound (a := a) (b := b) ind (by
    intro x u
    rcases mem_union.mp u with p|hx
    · rcases mem_union.mp p with q|q
      · simp [(mem_filter.mp (sub q)).2]
      · simp [(mem_filter.mp q).2]
    · obtain ⟨rfl⟩ := mem_singleton.mp hx
      simp [ez])
  have out : z ∉ T ∪ group L b := by
    rw [mem_union]
    rintro (p|p)
    · have lt : L z = {a} := (mem_filter.mp (sub p)).2
      rw [ez] at lt
      have hb : b ∈ ({a} : Finset (Fin 6)) := by
        rw [← lt]; exact mem_insert_of_mem (mem_singleton_self b)
      exact ne (mem_singleton.mp hb).symm
    · have lt : L z = {b} := (mem_filter.mp p).2
      rw [ez] at lt
      have ha : a ∈ ({b} : Finset (Fin 6)) := by
        rw [← lt]; exact mem_insert_self a {b}
      exact ne (mem_singleton.mp ha)
  rw [card_union_of_disjoint ((disjoint_singleton_right).mpr out), card_singleton,
    card_union_of_disjoint dis] at t
  have each (x) (_ : x ∈ group L a) :
      1 ≤ (neighborsIn A (group L b) x).card +
        if (neighborsIn A (group L b) x).card = 0 then 1 else 0 := by
    split <;> omega
  have c := sum_le_sum each
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← card_filter] at c
  change links A (group L a) (group L b) + T.card ≥ (group L a).card at c
  unfold T at t c
  omega

/-- Two classes share at most the product of their sizes of edges. -/
theorem links_le_card (G : SimpleGraph V) (S T : Finset V) : links G S T ≤ S.card * T.card := by
  unfold links
  calc
    ∑ x ∈ S, (neighborsIn G T x).card ≤ ∑ _x ∈ S, T.card :=
      sum_le_sum fun x _ => card_le_card (filter_subset _ _)
    _ = S.card * T.card := by rw [sum_const, smul_eq_mul]

/-- The empty vertices carry at most t(t − 1) ordered edges among themselves. -/
theorem Frozen.blank_inner :
    mass A (blank L) ≤ (blank L).card * ((blank L).card - 1) := by
  have each (x) (m : x ∈ blank L) : (neighborsIn A (blank L) x).card ≤ (blank L).card - 1 := by
    have s : neighborsIn A (blank L) x ⊆ (blank L).erase x := by
      intro y u
      obtain ⟨my, xy⟩ := mem_neighbors.mp u
      exact mem_erase.mpr ⟨xy.ne.symm, my⟩
    simpa only [card_erase_of_mem m] using card_le_card s
  have t := sum_le_sum (s := blank L) each
  change mass A (blank L) ≤ _ at t
  rw [sum_const, smul_eq_mul] at t
  exact t

end Erdos151
