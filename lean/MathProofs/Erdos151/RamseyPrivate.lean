import MathProofs.Erdos151.RamseyFrozen

/-! Incidences between empty and singleton labels in a frozen layer.
The six groups of private vertices are disjoint. A group of four must
receive an edge from every empty vertex, and no two of those vertices
can have the same unique neighbor in the group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {D P : Finset V}

theorem Independent.insert_with [DecidableEq V] (i : Independent G P) {x : V}
    (avoid : ∀ y ∈ P, ¬ G.Adj x y) : Independent G (insert x P) := by
  intro a b u v e
  rcases mem_insert.mp u with rfl|p <;> rcases mem_insert.mp v with rfl|q
  · exact e.ne rfl
  · exact avoid _ q e
  · exact avoid _ p e.symm
  · exact i p q e

/-- In a triangle-free graph, an independent set of maximum size k
receives at least 2|D| − k incidences from a disjoint set D. -/
theorem Thin.into_maximum [DecidableEq V] {k : ℕ} (h : Thin G (D ∪ P) k)
    (s : P.card = k) (i : Independent G P) (dis : Disjoint D P) :
    2 * D.card ≤ (∑ x ∈ D, (neighborsIn G P x).card) + k := by
  let T := D.filter fun x => (neighborsIn G P x).card = 1
  have each (x) (u : x ∈ D) :
      2 ≤ (neighborsIn G P x).card + if (neighborsIn G P x).card = 1 then 1 else 0 := by
    have nz : (neighborsIn G P x).card ≠ 0 := by
      intro empty
      have t := h.cap (insert x P) (insert_subset (mem_union_left _ u) subset_union_right)
        (i.insert_with fun y v e => (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp empty))
          ⟨y,mem_neighbors.mpr ⟨v,e⟩⟩)
      rw [card_insert_of_notMem (disjoint_left.mp dis u),s] at t
      omega
    split <;> omega
  have scarce (y) (v : y ∈ P) : (neighborsIn G T y).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x z a b
    obtain ⟨tx,yx⟩ := mem_neighbors.mp a
    obtain ⟨tz,yz⟩ := mem_neighbors.mp b
    obtain ⟨dx,nx⟩ := mem_filter.mp tx
    obtain ⟨dz,nz⟩ := mem_filter.mp tz
    have free : ¬ G.Adj x z :=
      h.tf (mem_union_right _ v) (mem_union_left _ dx) (mem_union_left _ dz) yx yz
    have avoid {w} (e : G.Adj y w) (one : (neighborsIn G P w).card = 1) :
        ∀ t ∈ P.erase y, ¬ G.Adj w t := by
      intro t m r
      obtain ⟨ne,u⟩ := mem_erase.mp m
      exact ne (card_le_one_iff.mp one.le (mem_neighbors.mpr ⟨u,r⟩)
        (mem_neighbors.mpr ⟨v,e.symm⟩))
    have good : Independent G (insert x (insert z (P.erase y))) := by
      apply ((i.subset (erase_subset y P)).insert_with (avoid yz nz)).insert_with
      intro t m
      rcases mem_insert.mp m with rfl|r
      · exact free
      · exact avoid yx nx _ r
    by_contra ne
    have outside (w) (m : w ∈ D) : w ∉ P.erase y :=
      fun a => disjoint_left.mp dis m (mem_erase.mp a).2
    have cap := h.cap _ (insert_subset (mem_union_left _ dx)
      (insert_subset (mem_union_left _ dz) ((erase_subset y P).trans subset_union_right))) good
    have out : x ∉ insert z (P.erase y) := fun m => (mem_insert.mp m).elim ne (outside x dx)
    rw [card_insert_of_notMem out,
      card_insert_of_notMem (outside z dz),card_erase_of_mem v,s] at cap
    omega
  have upper := sum_le_sum scarce
  have single (x) (m : x ∈ T) : (neighborsIn G P x).card = 1 := (mem_filter.mp m).2
  rw [incidence_flip,sum_congr rfl single,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at upper
  have lower := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at lower
  unfold T at upper
  omega

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-- Necessary conditions for a six-mark extension. -/
structure Frozen.Rows (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) : Prop where
  thin : Thin A univ 8
  apart : ∀ x y, A.Adj x y → Disjoint (L x) (L y)
  degree : ∀ x, (neighborsIn A univ x).card + (L x).card ≤ 9
  marks : ∀ I : Finset (Fin 34), Independent A I → I.card ≤ 3 + (I.biUnion L).card

open Frozen

set_option synthInstance.maxSize 2048 in
theorem Frozen.conditions {q d : ℕ} {X : Fin q → Finset (Fin q)}
    {L : Fin q → Finset (Fin d)} {full : Bool}
    (ok : layerTest 9 6 30 118 134 X L full = true) :
    (∀ i, (X i).card + (L i).card ≤ 9) ∧
    (∀ i j, j ∈ X i → Disjoint (L i) (L j)) ∧
    (∀ i j, i ≠ j → j ∉ X i → ¬Disjoint (X i) (X j) ∨ ¬Disjoint (L i) (L j)) ∧
    (∀ i j, j ∉ L i → ∃ z ∈ X i, j ∈ L z) ∧
    (∀ j, 6 ≤ (univ.filter fun i => j ∈ L i).card + 1) ∧
    (∀ I : Finset (Fin q), (∀ i ∈ I, Disjoint I (X i)) → I.card + d ≤ 9 + (I.biUnion L).card) := by
  unfold layerTest at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨deg,edge,pair,cross,low,_,_,_,cap⟩ := ok
  exact ⟨fun i => (deg i).2.2.2.1,fun i j e => (edge i j e).2.2,pair,cross,
    fun j => (low j).1,fun I m => (cap I m).2⟩

theorem Frozen.of_layer {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ} {full : Bool}
    (r : ResidualGraph lo hi X) (ok : layerTest 9 6 30 118 134 X L full = true) :
    Rows r.graph L := by
  obtain ⟨deg,edge,_,_,_,cap⟩ := conditions ok
  refine ⟨⟨?_,?_⟩,fun x y e => edge x y e,?_,?_⟩
  · intro x y z _ _ _ xy xz yz
    exact disjoint_left.mp (r.edge x y xy).2 xz yz
  · intro I _ i
    exact r.cap I (fun _ u => disjoint_left.mpr fun _ v e => i u v e)
  · intro x
    have row : neighborsIn r.graph univ x = X x := by
      ext y
      rw [mem_neighbors]
      exact ⟨And.right,fun e => ⟨mem_univ _,e⟩⟩
    rw [row]
    exact deg x
  · intro I i
    have := cap I (fun _ u => disjoint_left.mpr fun _ v e => i u v e)
    omega

def Frozen.blank (L : Fin 34 → Finset (Fin 6)) := univ.filter fun i => (L i).card = 0
def Frozen.group (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) := univ.filter fun i => L i = {a}
def Frozen.rich (L : Fin 34 → Finset (Fin 6)) := univ.filter fun a => (group L a).card = 4

theorem Frozen.blank_disjoint (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :
    Disjoint (blank L) (group L a) := by
  apply disjoint_left.mpr
  intro x b g
  have p := (mem_filter.mp b).2
  rw [(mem_filter.mp g).2,card_singleton] at p
  omega

theorem Frozen.groups_disjoint {a b : Fin 6} (ne : a ≠ b) :
    Disjoint (group L a) (group L b) := by
  apply disjoint_left.mpr
  intro x i j
  exact ne (singleton_inj.mp ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))

theorem Frozen.Rows.blanks (h : Rows A L) : Thin A (blank L) 3 := by
  refine ⟨(h.thin.restrict (subset_univ _)).tf,?_⟩
  intro I s i
  have u : I.biUnion L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a t
    obtain ⟨x,m,p⟩ := mem_biUnion.mp t
    rw [card_eq_zero.mp (mem_filter.mp (s m)).2] at p
    exact notMem_empty _ p
  have := h.marks I i
  rwa [u,card_empty,add_zero] at this

theorem Frozen.Rows.private_part (h : Rows A L) (a : Fin 6) :
    Thin A (blank L ∪ group L a) 4 ∧ Independent A (group L a) := by
  refine ⟨⟨(h.thin.restrict (subset_univ _)).tf,?_⟩,?_⟩
  · intro I s i
    have sub : I.biUnion L ⊆ {a} := by
      intro y u
      obtain ⟨x,m,t⟩ := mem_biUnion.mp u
      rcases mem_union.mp (s m) with b|g
      · rw [card_eq_zero.mp (mem_filter.mp b).2] at t
        exact (notMem_empty _ t).elim
      · rwa [← (mem_filter.mp g).2]
    have := h.marks I i
    have v := card_le_card sub
    rw [card_singleton] at v
    omega
  · intro x y i j e
    have s := h.apart _ _ e
    rw [(mem_filter.mp i).2,(mem_filter.mp j).2] at s
    exact disjoint_left.mp s (mem_singleton_self _) (mem_singleton_self _)

theorem Frozen.Rows.private_cap (h : Rows A L) (a : Fin 6) : (group L a).card ≤ 4 :=
  (h.private_part a).1.cap _ subset_union_right (h.private_part a).2

theorem Frozen.Rows.contact (h : Rows A L) {x} (m : x ∈ blank L)
    {a : Fin 6} (size : (group L a).card = 4) :
    1 ≤ (neighborsIn A (group L a) x).card := by
  apply Nat.succ_le_of_lt
  apply card_pos.mpr
  by_contra no
  obtain ⟨t,i⟩ := h.private_part a
  have cap := t.cap _ (insert_subset (mem_union_left _ m) subset_union_right)
    (i.insert_with (fun y u e => no ⟨y,mem_neighbors.mpr ⟨u,e⟩⟩))
  rw [card_insert_of_notMem (disjoint_left.mp (blank_disjoint L a) m),size] at cap
  omega

theorem Frozen.Rows.mass_private (h : Rows A L) :
    mass A univ ≤ 238 + (blank L).card + ∑ a, (group L a).card := by
  have point (x : Fin 34) (_ : x ∈ (univ : Finset (Fin 34))) :
      (neighborsIn A univ x).card ≤ 7 + (if (L x).card = 0 then 1 else 0) +
        ∑ a : Fin 6, if L x = {a} then 1 else 0 := by
    have d := h.degree x
    have t := h.thin.deg (mem_univ x)
    by_cases one : (L x).card = 1
    · obtain ⟨a,e⟩ := card_eq_one.mp one
      simpa [e] using t
    split <;> omega
  have n := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← sum_filter,sum_const,smul_eq_mul,mul_one,sum_comm] at n
  simp only [← card_filter] at n
  exact n

theorem Frozen.Rows.rich_lower (h : Rows A L) :
    mass A univ ≤ 256 + (blank L).card + (rich L).card := by
  have each (a : Fin 6) (_ : a ∈ (univ : Finset (Fin 6))) :
      (group L a).card ≤ 3 + if (group L a).card = 4 then 1 else 0 := by
    have := h.private_cap a
    split <;> omega
  have n := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_filter,
    sum_const,smul_eq_mul,mul_one] at n
  have := h.mass_private
  unfold rich
  omega

theorem Frozen.Rows.blank_budget (h : Rows A L) :
    (rich L).card * (2 * (blank L).card - 4) + mass A (blank L) ≤ (blank L).card * 8 := by
  have low (a) (u : a ∈ rich L) :
      2 * (blank L).card - 4 ≤ ∑ x ∈ blank L, (neighborsIn A (group L a) x).card := by
    obtain ⟨r,i⟩ := h.private_part a
    have := r.into_maximum (mem_filter.mp u).2 i (blank_disjoint _ _)
    omega
  have high (x) (_ : x ∈ blank L) :
      (∑ a ∈ rich L, (neighborsIn A (group L a) x).card) +
        (neighborsIn A (blank L) x).card ≤ 8 := by
    let f := fun a => neighborsIn A (group L a) x
    have sep : ((rich L) : Set (Fin 6)).PairwiseDisjoint f := by
      intro a _ b _ ne
      exact (groups_disjoint ne).mono (filter_subset _ _) (filter_subset _ _)
    have dis : Disjoint ((rich L).biUnion f) (neighborsIn A (blank L) x) := by
      apply disjoint_left.mpr
      intro i b d
      obtain ⟨a,_,e⟩ := mem_biUnion.mp b
      exact disjoint_left.mp (blank_disjoint L a) (mem_neighbors.mp d).1 (mem_neighbors.mp e).1
    have s : (rich L).biUnion f ∪ neighborsIn A (blank L) x ⊆ neighborsIn A univ x := by
      apply union_subset _ (filter_subset_filter _ (subset_univ _))
      intro i u
      obtain ⟨a,_,p⟩ := mem_biUnion.mp u
      exact mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp p).2⟩
    have t := (card_le_card s).trans (h.thin.deg (mem_univ x))
    rw [card_union_of_disjoint dis,card_biUnion sep] at t
    exact t
  have l := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_comm] at l
  have u := sum_le_sum high
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  exact (Nat.add_le_add_right l _).trans u

theorem Frozen.Rows.mass_bound (h : Rows A L) : mass A univ ≤ 266 := by
  have ht := h.blanks.excludes (ramsey_four _)
  have b := h.blank_budget
  have c := h.rich_lower
  have cap : (rich L).card ≤ 6 := by simpa using card_le_univ (rich L)
  have lb := (edge_bounds 3 (by decide) h.blanks).2
  obtain ⟨_,even⟩ := mass_even A univ
  by_contra! many
  have cases : (blank L).card = 6 ∨ (blank L).card = 7 ∨ (blank L).card = 8 := by omega
  rcases cases with t|t|t
  · rw [t] at b lb
    change 6 ≤ mass A (blank L) at lb
    omega
  · rw [t] at b lb
    change 12 ≤ mass A (blank L) at lb
    omega
  · rw [t] at b lb
    change 20 ≤ mass A (blank L) at lb
    omega

/-- No 134-edge residual supports the frozen test, with or without a
spanning copy of the certified 129-edge graph. -/
theorem reject_134 {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (high : 268 ≤ ∑ i, (X i).card) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have r := residual_of_layer ok
    have b := (Frozen.of_layer r ok).mass_bound
    rw [r.mass_eq] at b
    omega

end Erdos151
