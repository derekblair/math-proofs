import MathProofs.Erdos151.RamseyLinkedRows110
import MathProofs.Erdos151.RamseyDouble106

/-! Pass from the frozen layout to the six marks, keeping the actual
counts of edges between rows. A shared double is precisely an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.LinkedGraph110
open Frozen LinkedRows110

abbrev Point := Fin 34
variable {A : SimpleGraph Point} {L : Point → Finset Mark} {a b : Mark}

def graph (L : Point → Finset Mark) : SimpleGraph Mark where
  Adj a b := a ≠ b ∧ ∃ x ∈ twice L, a ∈ L x ∧ b ∈ L x
  symm := by
    constructor
    rintro a b ⟨ne,x,i,u,v⟩
    exact ⟨ne.symm,x,i,v,u⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

def price (A : SimpleGraph Point) (L : Point → Finset Mark) (a b : Mark) :=
  links A (row L a) (row L b)

theorem shared (ne : a ≠ b) : (graph L).Adj a b ↔ ∃ x, L x = {a,b} := by
  constructor
  · rintro ⟨_,x,i,u,v⟩
    exact ⟨x,(eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr v))
      (by rw [(mem_filter.mp i).2,card_pair_eq_two_iff.mpr ne])).symm⟩
  rintro ⟨x,e⟩
  exact ⟨ne,x,mem_filter.mpr ⟨mem_univ _,by rw [e,card_pair_eq_two_iff.mpr ne]⟩,
    by rw [e]; simp,by rw [e]; simp⟩

theorem frequency (h : Double106.Layout A L) (a : Mark) :
    freq (graph L) a = (through L a).card := by
  obtain ⟨f,inj,data⟩ := h.rows.full_partners (w := a) fun i _ => h.full i
  have eq : neighborsIn (graph L) univ a = (through L a).image f := by
    ext b
    constructor
    · intro j
      obtain ⟨ne,x,i,u,v⟩ := (mem_neighbors.mp j).2
      have k : x ∈ through L a := mem_filter.mpr ⟨i,u⟩
      rw [(data x k).2,mem_insert,mem_singleton] at v
      exact mem_image.mpr ⟨x,k,(v.resolve_left ne.symm).symm⟩
    intro j
    obtain ⟨x,k,rfl⟩ := mem_image.mp j
    obtain ⟨m,e⟩ := data x k
    exact mem_neighbors.mpr ⟨mem_univ _,(shared (L := L) (mem_erase.mp m).1.symm).mpr ⟨x,e⟩⟩
  rw [freq,eq,card_image_of_injOn inj]

theorem length (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2) (a : Mark) :
    (row L a).card = 4 + freq (graph L) a := by
  have eq : group L a ∪ through L a = row L a := by
    ext x
    simp only [through,group,twice,row,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro (j|j)
      · rw [j]; simp
      exact j.2
    intro i
    by_cases two : (L x).card = 2
    · exact .inr ⟨two,i⟩
    exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
      (by rw [card_singleton]; have := small x; omega)).symm
  have dis : Disjoint (group L a) (through L a) := by
    apply disjoint_left.mpr
    intro x u v
    have two := (mem_filter.mp (mem_filter.mp v).1).2
    rw [(mem_filter.mp u).2,card_singleton] at two
    omega
  rw [← eq,card_union_of_disjoint dis,h.full,frequency h]

theorem counts (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (s : (∑ x, (L x).card) = 40) :
    mass (graph L) univ = 16 ∧ ∀ b, 2 ≤ freq (graph L) b ∧ freq (graph L) b ≤ 4 := by
  constructor
  · have count := sum_congr (s₁ := (univ : Finset Mark)) rfl fun a _ => length h small a
    rw [sum_rows,s,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at count
    change 40 = 6*4 + mass (graph L) univ at count
    omega
  intro b
  have := h.rows.thin.cap _ (subset_univ _) (h.rows.row_ind b)
  rw [length h small] at this
  exact ⟨by rw [frequency h]; exact h.many b,by omega⟩

theorem overlap (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2) (ne : a ≠ b) :
    (row L a ∩ row L b).card = if (graph L).Adj a b then 1 else 0 := by
  have lab (x) (j : x ∈ row L a ∩ row L b) : L x = {a,b} := by
    obtain ⟨u,v⟩ := mem_inter.mp j
    exact (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp u).2 (singleton_subset_iff.mpr (mem_filter.mp v).2))
      (by rw [card_pair_eq_two_iff.mpr ne]; exact small x)).symm
  split
  next e =>
    obtain ⟨x,k⟩ := (shared (L := L) ne).mp e
    have i : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,by rw [k,card_pair_eq_two_iff.mpr ne]⟩
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    rw [mem_singleton]
    constructor
    · intro j
      exact (h.unique i (k.trans (lab y j).symm)).symm
    rintro rfl
    simp [row,k]
  next no =>
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x j =>
      no ((shared (L := L) ne).mpr ⟨x,lab x j⟩))

theorem good (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (g : Hot105.Good A L a) : Good (graph L) a := by
  have six := g.1
  rw [length h small] at six
  refine ⟨by omega,?_⟩
  intro b big
  have ne : a ≠ b := by rintro rfl; omega
  obtain ⟨x,i,u⟩ := mem_biUnion.mp (g.2.1 b (by rw [length h small]; omega))
  have pos := card_pos.mpr (show (row L a ∩ row L b).Nonempty from
    ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,i⟩⟩)
  rw [overlap h small ne] at pos
  by_contra no
  rw [ite_eq_right no] at pos
  omega

/-- The other mark of a double through an unlinked six occurs at
least three times. At least four doubles therefore meet its label. -/
theorem unlinked (h : Double106.Layout A L) (g : Good (graph L) a)
    (no : Unlinked (graph L) a) : links A (through L a) (twice L) ≤ 8 := by
  obtain ⟨f,_,data⟩ := h.rows.full_partners (w := a) fun i _ => h.full i
  have two := g.1
  rw [frequency h] at two
  have line (x) (j : x ∈ through L a) : (neighborsIn A (twice L) x).card ≤ 4 := by
    let b := f x
    have ne : a ≠ b := (mem_erase.mp (data x j).1).1.symm
    have e : L x = {a,b} := (data x j).2
    have more := no b ((shared (L := L) ne).mpr ⟨x,e⟩)
    rw [frequency h] at more
    have both : (through L a ∩ through L b).card ≤ 1 := by
      have eq (y) (i : y ∈ through L a ∩ through L b) : x = y := by
        obtain ⟨u,v⟩ := mem_inter.mp i
        apply h.unique (mem_filter.mp j).1
        rw [e]
        exact eq_of_subset_of_card_le
          (insert_subset (mem_filter.mp u).2 (singleton_subset_iff.mpr (mem_filter.mp v).2))
          (by rw [card_pair_eq_two_iff.mpr ne,(mem_filter.mp (mem_filter.mp u).1).2])
      exact card_le_one_iff.mpr fun {y z} u v => (eq y u).symm.trans (eq z v)
    have dis : Disjoint (through L a ∪ through L b) (neighborsIn A (twice L) x) := by
      apply disjoint_left.mpr
      intro y i k
      have apart : ∀ ⦃z⦄, z ∈ L x → z ∉ L y :=
        disjoint_left.mp (h.rows.apart x y (mem_neighbors.mp k).2)
      rcases mem_union.mp i with u|v
      · exact apart (mem_filter.mp j).2 (mem_filter.mp u).2
      exact apart (show b ∈ L x by rw [e]; simp) (mem_filter.mp v).2
    have count := card_le_card (show through L a ∪ through L b ∪
        neighborsIn A (twice L) x ⊆ twice L from
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
    rw [card_union_of_disjoint dis,h.size] at count
    have := card_union_add_card_inter (through L a) (through L b)
    have := h.many b
    omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,two] at total
  exact total

end Erdos151.LinkedGraph110
