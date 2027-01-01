import MathProofs.Erdos151.RamseyNames

/-! Locate the missing pairs among the five long marks. A triple
cannot coexist with both pairs through one of its marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {w a b : Fin 6} {T : Finset (Fin 6)}

def Frozen.fan (T : Finset (Fin 6)) (a : Fin 6) :=
  (T.erase a).image fun b => ({a,b} : Finset (Fin 6))

theorem Frozen.size_fan (u : a ∈ T) : (fan T a).card = T.card - 1 := by
  rw [fan,card_image_of_injOn,card_erase_of_mem u]
  intro b m c _ e
  change ({a,b} : Finset (Fin 6)) = {a,c} at e
  have t : b ∈ ({a,c} : Finset (Fin 6)) := by
    rw [← e]
    simp
  exact mem_singleton.mp ((mem_insert.mp t).resolve_left (mem_erase.mp m).1)

theorem Frozen.fan_info (u : a ∈ T) (out : w ∉ T) {s} (m : s ∈ fan T a) :
    s ∈ pairsOff w ∧ a ∈ s ∧ s ⊆ T := by
  obtain ⟨b,v,rfl⟩ := mem_image.mp m
  obtain ⟨ne,t⟩ := mem_erase.mp v
  have sub : ({a,b} : Finset (Fin 6)) ⊆ T := insert_subset u (singleton_subset_iff.mpr t)
  exact ⟨mem_pairsOff.mpr ⟨fun p => out (sub p),card_pair_eq_two_iff.mpr ne.symm⟩,
    mem_insert_self _ _,sub⟩

theorem Frozen.Short.capacity (h : Short A L w) (ne : a ≠ w) {U : Finset (Finset (Fin 6))}
    (more : ∀ s ∈ U, s ∈ names L ∧ a ∈ s ∧ s ∉ pairsOff w) :
    (group L a).card + U.card ≤ 4 + ((omitted L w).filter fun s => a ∈ s).card := by
  let J := (univ : Finset (Fin 6)).erase w
  have u : a ∈ J := mem_erase.mpr ⟨ne,mem_univ _⟩
  have e {s} (p : s ∈ fan J a) := fan_info u (notMem_erase w univ) p
  have sub : fan J a ∪ U ⊆ spokesAt L a ∪ ((omitted L w).filter fun s => a ∈ s) := by
    intro s m
    rcases mem_union.mp m with f|p
    · obtain ⟨t,r,_⟩ := e f
      by_cases k : s ∈ names L
      · exact mem_union_left _ (mem_filter.mpr ⟨k,r⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,k⟩,r⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(more s p).1,(more s p).2.1⟩)
  have d : Disjoint (fan J a) U :=
    disjoint_left.mpr fun s p q => (more s q).2.2 (e p).1
  have t := (card_le_card sub).trans (card_union_le _ _)
  have n : J.card = 5 := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [card_union_of_disjoint d,size_fan u,n] at t
  have := h.count_row a
  have := h.rest a ne
  omega

theorem Frozen.Short.partner (h : Short A L w) (ne : a ≠ w)
    (e : {w,a} ∈ spokesAt L w) (full : (group L a).card = 4) :
    ∃ s ∈ omitted L w, a ∈ s := by
  have t := h.capacity ne (U := {{w,a}}) (by
    intro s m
    rw [mem_singleton] at m
    subst s
    exact ⟨(mem_filter.mp e).1,by simp,by simp [mem_pairsOff]⟩)
  rw [card_singleton] at t
  obtain ⟨s,u⟩ := card_pos.mp (show 0 < ((omitted L w).filter fun s => a ∈ s).card by omega)
  exact ⟨s,mem_filter.mp u⟩

theorem Frozen.Short.inside (h : Short A L w) (u : a ∈ T)
    {U : Finset (Finset (Fin 6))} (sub : ∀ s ∈ U, s ∈ names L ∧ a ∈ s ∧ s ⊆ T) :
    (group L a).card + U.card ≤ 3 + T.card := by
  let Y := (nonprivate L).filter fun x => L x ∈ U
  have sz : U.card ≤ Y.card := by
    have s : U ⊆ Y.image L := by
      intro t m
      obtain ⟨x,v,rfl⟩ := mem_image.mp (sub _ m).1
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨v,m⟩,rfl⟩
    exact (card_le_card s).trans card_image_le
  have d : Disjoint (group L a) Y := by
    apply disjoint_left.mpr
    intro x p q
    exact (mem_sdiff.mp (mem_filter.mp q).1).2
      (mem_once.mpr (by rw [(mem_filter.mp p).2,card_singleton]))
  have both (x) (m : x ∈ group L a ∪ Y) : a ∈ L x ∧ L x ⊆ T := by
    rcases mem_union.mp m with g|y
    · rw [(mem_filter.mp g).2]; exact ⟨mem_singleton_self _,singleton_subset_iff.mpr u⟩
    · exact (sub _ (mem_filter.mp y).2).2
  have ind : Independent A (group L a ∪ Y) :=
    (h.row_ind a).subset fun _ m => mem_filter.mpr ⟨mem_univ _,(both _ m).1⟩
  have inc : (group L a ∪ Y).biUnion L ⊆ T := by
    intro i m
    obtain ⟨x,p,v⟩ := mem_biUnion.mp m
    exact (both x p).2 v
  have c := h.marks _ ind
  rw [card_union_of_disjoint d] at c
  have := card_le_card inc
  omega

theorem Frozen.Short.internal_gap (h : Short A L w) (p : T ∈ triples L)
    (full : (group L a).card = 4) (u : a ∈ T) :
    ∃ s ∈ omitted L w, a ∈ s ∧ s ⊆ T := by
  have n := (mem_filter.mp p).2
  have f {s} (m : s ∈ fan T a) := fan_info u (h.triple_off p) m
  by_contra! no
  have j : T ∉ fan T a := by
    intro v
    have := (mem_pairsOff.mp (f v).1).2
    omega
  have r := h.inside u (U := insert T (fan T a)) (by
    intro s m
    rcases mem_insert.mp m with rfl|v
    · exact ⟨(mem_filter.mp p).1,u,Subset.rfl⟩
    refine ⟨?_,(f v).2⟩
    by_contra miss
    exact no s (mem_sdiff.mpr ⟨(f v).1,miss⟩) (f v).2.1 (f v).2.2)
  rw [card_insert_of_notMem j,size_fan u] at r
  omega


theorem Frozen.omitted_size {s} (m : s ∈ omitted L w) : s.card = 2 :=
  (mem_pairsOff.mp (mem_sdiff.mp m).1).2

theorem Frozen.Short.triple_fan (h : Short A L w) (p : T ∈ triples L)
    (full : ∀ i, (group L i).card = 4) (n : (omitted L w).card = 2)
    (ne : a ≠ w) (e : {w,a} ∈ spokesAt L w) : a ∈ T ∧ omitted L w = fan T a := by
  have k := (mem_filter.mp p).2
  have u : a ∈ T := by
    by_contra no
    obtain ⟨s,m,v⟩ := h.partner ne e (full a)
    obtain ⟨r,j⟩ := card_eq_one.mp
      (show ((omitted L w).erase s).card = 1 by rw [card_erase_of_mem m,n])
    have small := omitted_size (mem_erase.mp
      (show r ∈ (omitted L w).erase s by rw [j]; simp)).2
    have sub : T ⊆ r := by
      intro b i
      obtain ⟨t,l,o,z⟩ := h.internal_gap p (full b) i
      have d : t ≠ s := by rintro rfl; exact no (z v)
      have f : t ∈ (omitted L w).erase s := mem_erase.mpr ⟨d,l⟩
      rw [j,mem_singleton] at f
      exact f ▸ o
    have := card_le_card sub
    omega
  have dist : T ≠ {w,a} := by
    intro t
    rw [t,card_pair_eq_two_iff.mpr ne.symm] at k
    omega
  have c := h.capacity ne (U := {T,{w,a}}) (by
    intro s m
    rcases mem_insert.mp m with rfl|r
    · exact ⟨(mem_filter.mp p).1,u,fun q => by have := (mem_pairsOff.mp q).2; omega⟩
    rw [mem_singleton] at r
    subst s
    exact ⟨(mem_filter.mp e).1,by simp,by simp [mem_pairsOff]⟩)
  rw [full,card_pair_eq_two_iff.mpr dist] at c
  have all : ((omitted L w).filter fun s => a ∈ s) = omitted L w :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨u,Eq.symm (eq_of_subset_of_card_le ?_ (by rw [size_fan u,k,n]))⟩
  intro s m
  obtain ⟨b,v,rfl⟩ := mem_image.mp m
  obtain ⟨ab,bT⟩ := mem_erase.mp v
  obtain ⟨s,j,bm,_⟩ := h.internal_gap p (full b) bT
  have am := (mem_filter.mp (show s ∈ (omitted L w).filter fun t => a ∈ t by rw [all]; exact j)).2
  have eq : {a,b} = s := eq_of_subset_of_card_le
    (insert_subset am (singleton_subset_iff.mpr bm))
    (by rw [card_pair_eq_two_iff.mpr ab.symm,omitted_size j])
  rwa [eq]

theorem Frozen.one_gap (n : (omitted L w).card = 1) (d : a ≠ b)
    (u : ∃ s ∈ omitted L w, a ∈ s) (v : ∃ s ∈ omitted L w, b ∈ s) :
    omitted L w = {{a,b}} := by
  obtain ⟨s,m,i⟩ := u
  obtain ⟨t,p,j⟩ := v
  have eq := card_le_one_iff.mp n.le p m
  subst t
  have e : {a,b} = s := eq_of_subset_of_card_le
    (insert_subset i (singleton_subset_iff.mpr j))
    (by rw [card_pair_eq_two_iff.mpr d,omitted_size m])
  rw [e]
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by rw [card_singleton,n])).symm

end Erdos151
