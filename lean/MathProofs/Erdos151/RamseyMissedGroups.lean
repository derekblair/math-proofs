import MathProofs.Erdos151.RamseyMissedClasses

/-! Separate the private, common and square entries in either row
of the repeated pair. The sizes of the remaining groups are forced
by equality in the sum of the six upper bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}
variable {r s : Fin 6}

theorem Square.private_places {K : Label} (sq : Square L K) (ne : r ≠ s)
    (cross : ¬ OnSide {r,s} K) (many : 4 ≤ (row L r ∩ row L s).card) :
    (group L r).card + 6 ≤ (row L r).card := by
  have choose : ∃ J, Square L J ∧ r ∈ J ∧ s ∉ J := by
    by_cases h : r ∈ K
    · exact ⟨K,sq,h,fun j => cross (Or.inl (insert_subset h (singleton_subset_iff.mpr j)))⟩
    have i := mem_other.mpr h
    exact ⟨other K,sq.flip,i,fun j => cross (Or.inr (insert_subset i (singleton_subset_iff.mpr j)))⟩
  obtain ⟨J,t,i,j⟩ := choose
  let C := row L r ∩ row L s
  have dis : Disjoint (group L r) C := by
    apply disjoint_left.mpr
    intro z g c
    have h : s ∈ L z := (mem_filter.mp (mem_inter.mp c).2).2
    rw [(mem_filter.mp g).2] at h
    exact ne (mem_singleton.mp h).symm
  have sep : Disjoint (group L r ∪ C) (cls L J) := by
    apply disjoint_left.mpr
    intro z m y
    rcases mem_union.mp m with g|c
    · have k := t.three
      rw [← mem_cls.mp y,(mem_filter.mp g).2,card_singleton] at k
      omega
    have h : s ∈ L z := (mem_filter.mp (mem_inter.mp c).2).2
    rw [mem_cls.mp y] at h
    exact j h
  have sub : group L r ∪ C ∪ cls L J ⊆ row L r := by
    intro z m
    rcases mem_union.mp m with n|y
    · rcases mem_union.mp n with g|c
      · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp g).2]; exact mem_singleton_self _⟩
      exact (mem_inter.mp c).1
    exact mem_filter.mpr ⟨mem_univ _,by rw [mem_cls.mp y]; exact i⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis,t.left] at bound
  change 4 ≤ C.card at many
  omega

/-- The two groups of size three are on the leaf side. The six
marks are distinct because their union has cardinality six. -/
def PrivateCounts (L : Point → Label) (a : Point) (r s : Fin 6) : Prop :=
  (group L r).card = 1 ∧ (group L s).card = 2 ∧
  ∃ u v i j : Fin 6, u ∉ L a ∧ v ∉ L a ∧
    ({i,j} : Label) ∪ ({r,s} ∪ {u,v}) = univ ∧
    (group L u).card = 3 ∧ (group L v).card = 3 ∧
    (group L i).card = 4 ∧ (group L j).card = 4

theorem MissedPair.private_counts (p : MissedPair A L x a b)
    (total : (once L).card = 17) (ne : r ≠ s)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s})
    (cross : ¬ OnSide {r,s} (L b))
    (short : (row L r).card = 7) (long : (row L s).card = 8) :
    PrivateCounts L a r s := by
  obtain ⟨P,_,inside,_,copies⟩ := p.copies
  have mx : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,p.two⟩
  have pos : 0 < ((twice L).erase x).card := by
    rw [card_erase_of_mem mx,p.data.four]; decide
  obtain ⟨d,m⟩ := card_pos.mp pos
  obtain ⟨nx,t⟩ := mem_erase.mp m
  have eq := (copies d t nx).symm.trans (same d t nx)
  subst P
  have sq := p.balanced same cross
  have shared := p.shared inside same
  have h := sq.private_places ne cross shared
  have k := sq.private_places ne.symm (by rwa [pair_comm]) (by rwa [inter_comm])
  obtain ⟨u,v,diff,out,away,small,few⟩ := p.leaf_cell sq
  have dis : Disjoint ({r,s} : Label) {u,v} := by
    apply disjoint_left.mpr
    intro z c e
    rcases mem_insert.mp e with rfl|j
    · exact out (inside c)
    rw [mem_singleton.mp j] at c
    exact away (inside c)
  let W : Label := {r,s} ∪ {u,v}
  have two : (univ \ W).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold W
    rw [card_union_of_disjoint dis,card_pair_eq_two_iff.mpr ne,card_pair_eq_two_iff.mpr diff]
  obtain ⟨i,j,ij,rest⟩ := card_eq_two.mp two
  have all := sdiff_union_of_subset (subset_univ W)
  rw [rest] at all
  have count := sum_sdiff (f := fun z => (group L z).card) (subset_univ W)
  rw [rest,sum_pair ij,← Frozen.private_total,total] at count
  unfold W at count
  rw [sum_union dis,sum_pair ne,sum_pair diff] at count
  have := p.data.rows.private_cap i
  have := p.data.rows.private_cap j
  exact ⟨by omega,by omega,u,v,i,j,out,away,all,by omega,by omega,by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
