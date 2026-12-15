import MathProofs.Erdos151.RamseyShortDual

/-! Encode a short layer by its singleton multiplicities and the set
of its other labels. Even a repeated pair would require two groups
of fewer than four private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {w a b : Fin 6} {x y : Fin 34}

def Frozen.nonprivate (L : Fin 34 → Finset (Fin 6)) := univ \ once L
def Frozen.names (L : Fin 34 → Finset (Fin 6)) := (nonprivate L).image L
def Frozen.pairsOff (w : Fin 6) := (univ.erase w).powersetCard 2
def Frozen.omitted (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) := pairsOff w \ names L
def Frozen.spokesAt (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) :=
  (names L).filter fun s => w ∈ s
def Frozen.triples (L : Fin 34 → Finset (Fin 6)) :=
  (names L).filter fun s => s.card = 3

theorem Frozen.mem_pairsOff {s : Finset (Fin 6)} :
    s ∈ pairsOff w ↔ w ∉ s ∧ s.card = 2 := by
  rw [pairsOff,mem_powersetCard]
  exact and_congr_left' ⟨fun sub m => notMem_erase _ _ (sub m),
    fun no i m => mem_erase.mpr ⟨fun e => no (e ▸ m),mem_univ _⟩⟩

theorem ShortRows.private_pair (r : ShortRows L) (ne : a ≠ b) :
    (once L).card ≤ (group L a).card + (group L b).card + 16 := by
  have m : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have t := sum_le_sum (s := (univ.erase a).erase b) fun i _ => (r.2.1 i).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin] at t
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ m]
  omega

theorem Frozen.Rows.duplicate (h : Rows A L) (diff : x ≠ y)
    (same : L x = L y) (two : (L x).card = 2) (m : a ∈ L x) : (group L a).card ≤ 3 := by
  have u (i) (p : i ∈ insert x (insert y (group L a))) : a ∈ L i ∧ L i ⊆ L x := by
    rcases mem_insert.mp p with rfl|t
    · exact ⟨m,Subset.rfl⟩
    rcases mem_insert.mp t with rfl|v
    · exact ⟨same ▸ m,same.symm.subset⟩
    rw [(mem_filter.mp v).2]
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr m⟩
  have ind : Independent A (insert x (insert y (group L a))) :=
    (h.row_ind a).subset fun _ p => mem_filter.mpr ⟨mem_univ _,(u _ p).1⟩
  have sub : (insert x (insert y (group L a))).biUnion L ⊆ L x := by
    intro i t
    obtain ⟨z,p,v⟩ := mem_biUnion.mp t
    exact (u z p).2 v
  have out (z) (e : L x = L z) : z ∉ group L a := by
    intro v
    rw [e,(mem_filter.mp v).2,card_singleton] at two
    omega
  have c := h.marks _ ind
  have no : x ∉ insert y (group L a) := fun p => (mem_insert.mp p).elim diff (out x rfl)
  rw [card_insert_of_notMem no,card_insert_of_notMem (out y same)] at c
  have := card_le_card sub
  omega

structure Frozen.Short (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6))
    (w : Fin 6) : Prop extends Rows A L where
  data : ShortRows L
  positive : ∀ x, 0 < (L x).card
  five : (row L w).card = 5
  rest : ∀ a, a ≠ w → 7 ≤ (row L a).card ∧ (row L a).card ≤ 8
  small : ∀ z ∈ row L w, (L z).card ≤ 2

theorem ShortRows.excess (r : ShortRows L) :
    (∑ x, ((L x).card - 2)) ≤ 1 := by
  obtain ⟨_,_,s,p,e⟩ := r
  omega

theorem ShortRows.max_three (r : ShortRows L) (x) : (L x).card ≤ 3 := by
  have u := single_le_sum (f := fun i => (L i).card - 2) (fun _ _ => Nat.zero_le _)
    (mem_univ x)
  have := r.excess
  omega

theorem Frozen.Short.inj (h : Short A L w) : Set.InjOn L ↑(nonprivate L) := by
  intro x p y _ e
  by_contra diff
  have two : (L x).card = 2 := by
    have n := mt mem_once.mpr (mem_sdiff.mp p).2
    have pos := h.positive x
    have m : y ∈ univ.erase x := mem_erase.mpr ⟨Ne.symm diff,mem_univ _⟩
    have low := single_le_sum (f := fun i => (L i).card - 2) (fun _ _ => Nat.zero_le _) m
    have t := h.data.excess
    rw [← add_sum_erase _ _ (mem_univ x)] at t
    have := congrArg card e
    omega
  obtain ⟨a,b,ne,k⟩ := card_eq_two.mp two
  have u := h.duplicate diff e two (a := a) (by rw [k]; simp)
  have v := h.duplicate diff e two (a := b) (by rw [k]; simp)
  have := h.data.private_pair ne
  have := h.data.2.2.2.1
  omega

theorem Frozen.Short.label (h : Short A L w) {s} (m : s ∈ names L) :
    s.card = 2 ∨ s.card = 3 := by
  obtain ⟨x,u,rfl⟩ := mem_image.mp m
  have := mt mem_once.mpr (mem_sdiff.mp u).2
  have := h.positive x
  have := h.data.max_three x
  omega

theorem Frozen.Short.spoke (h : Short A L w) {s} (m : s ∈ spokesAt L w) :
    ∃ a, a ≠ w ∧ s = {w,a} := by
  obtain ⟨u,v⟩ := mem_filter.mp m
  have two : s.card = 2 := by
    have c := h.label u
    obtain ⟨x,_,rfl⟩ := mem_image.mp u
    have := h.small x (mem_filter.mpr ⟨mem_univ _,v⟩)
    omega
  obtain ⟨a,b,d,rfl⟩ := card_eq_two.mp two
  rcases mem_insert.mp v with e|e
  · exact ⟨b,by rw [e]; exact d.symm,by rw [e]⟩
  · rw [mem_singleton] at e
    exact ⟨a,by rw [e]; exact d,by rw [e,pair_comm]⟩

theorem Frozen.Short.triple_off (h : Short A L w) {s} (m : s ∈ triples L) : w ∉ s := by
  intro u
  obtain ⟨a,d,e⟩ := h.spoke (mem_filter.mpr ⟨(mem_filter.mp m).1,u⟩)
  have := (mem_filter.mp m).2
  rw [e,card_pair_eq_two_iff.mpr d.symm] at this
  omega

theorem Frozen.Short.count_triples (h : Short A L w) :
    (triples L).card + 68 = (∑ x, (L x).card) + (once L).card := by
  have eq : ((nonprivate L).filter fun x => (L x).card = 3) =
      univ.filter fun x => (L x).card = 3 := by
    ext x
    simp only [nonprivate,mem_filter,mem_sdiff,mem_once,mem_univ,true_and]
    omega
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      (L x).card - 2 = if (L x).card = 3 then 1 else 0 := by
    have := h.data.max_three x
    split <;> omega
  rw [triples,names,filter_image,card_image_of_injOn (h.inj.mono (filter_subset _ _)),
    eq,card_filter,← sum_congr rfl each]
  exact h.data.2.2.2.2

theorem Frozen.Short.count_row (h : Short A L w) (i : Fin 6) :
    (group L i).card + (spokesAt L i).card = (row L i).card := by
  let T := (nonprivate L).filter fun x => i ∈ L x
  have sub : group L i ⊆ once L := fun _ p =>
    mem_once.mpr (by rw [(mem_filter.mp p).2,card_singleton])
  have d : Disjoint (group L i) T :=
    disjoint_left.mpr fun _ p q => (mem_sdiff.mp (mem_filter.mp q).1).2 (sub p)
  have eq : row L i = group L i ∪ T := by
    ext x
    simp only [row,group,T,nonprivate,mem_union,mem_filter,mem_sdiff,mem_once,mem_univ,true_and]
    constructor
    · intro m
      by_cases p : (L x).card = 1
      · exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
          (by rw [card_singleton,p])).symm
      · exact .inr ⟨p,m⟩
    · rintro (p|p)
      · rw [p]; simp
      · exact p.2
  rw [spokesAt,names,filter_image,card_image_of_injOn (h.inj.mono (filter_subset _ _)),
    eq,card_union_of_disjoint d]

theorem Frozen.Short.count_omitted (h : Short A L w) :
    (omitted L w).card + 24 = (once L).card + (spokesAt L w).card + (triples L).card := by
  have eq : names L \ pairsOff w = spokesAt L w ∪ triples L := by
    ext s
    simp only [mem_sdiff,mem_pairsOff,mem_union,spokesAt,triples,mem_filter]
    by_cases m : s ∈ names L
    · have := h.label m
      grind
    · simp [m]
  have d : Disjoint (spokesAt L w) (triples L) :=
    disjoint_left.mpr fun _ p q => h.triple_off q (mem_filter.mp p).2
  have base : (pairsOff w).card = 10 := by
    rw [pairsOff,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  have names_size : (names L).card + (once L).card = 34 := by
    rw [names,card_image_of_injOn h.inj,nonprivate,card_sdiff_add_card_eq_card (subset_univ _),
      card_univ,Fintype.card_fin]
  have s := card_sdiff_add_card (pairsOff w) (names L)
  have t := card_sdiff_add_card (names L) (pairsOff w)
  rw [eq,card_union_of_disjoint d,union_comm] at t
  unfold omitted
  omega

end Erdos151
