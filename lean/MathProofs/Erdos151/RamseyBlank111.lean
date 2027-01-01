import MathProofs.Erdos151.RamseyPocketCover110

/-! An alternative single-blank price without any deletion floors.
Only the cases at 80 or fewer edges and the degree-four test remain. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Blank111
open Contact109 PocketCover110

variable {V : Type} {G : SimpleGraph V} {S M P : Finset V} {z : V}

/-- At most three private vertices per mark can miss the blank. -/
theorem four (h : Thin G S 7) (i : z ∈ S) (blank : ∀ a ∈ M, ¬ G.Adj z a)
    (c : Cut G (S.erase z) M P) : 4 ≤ (neighborsIn G S z).card := by
  let T := dual G S z
  let U := fun a => (T \ M).filter fun x => neighborsIn G M x = {a}
  have inc : M ⊆ T := by
    intro a j
    obtain ⟨ne,r⟩ := mem_erase.mp (c.centers j)
    exact mem_dual.mpr ⟨r,ne,blank a j⟩
  have small (a) (j : a ∈ M) : (U a).card ≤ 3 := by
    have left : U a ⊆ T \ M := filter_subset _ _
    have adj {x} (k : x ∈ U a) : G.Adj a x := by
      have m : a ∈ neighborsIn G M x := by rw [(mem_filter.mp k).2]; exact mem_singleton_self a
      exact (mem_neighbors.mp m).2.symm
    have miss {x y} (p : x ∈ U a) (q : y ∈ M.erase a) : ¬ G.Adj x y := by
      intro e
      have m := mem_neighbors.mpr ⟨(mem_erase.mp q).2,e⟩
      rw [(mem_filter.mp p).2] at m
      exact (mem_erase.mp q).1 (mem_singleton.mp m)
    have sub : U a ⊆ T := left.trans sdiff_subset
    have free : Independent G (U a ∪ M.erase a) := by
      intro x y u v
      rcases mem_union.mp u with u|u <;> rcases mem_union.mp v with v|v
      · exact (h.away i).tf (inc j) (sub u) (sub v) (adj u) (adj v)
      · exact miss u v
      · exact fun e => miss v u e.symm
      exact c.ind (mem_erase.mp u).2 (mem_erase.mp v).2
    have dis : Disjoint (U a) (M.erase a) :=
      disjoint_left.mpr fun _ u v => (mem_sdiff.mp (left u)).2 (mem_erase.mp v).2
    have t := (h.away i).cap _ (union_subset sub ((erase_subset _ _).trans inc)) free
    rw [card_union_of_disjoint dis,card_erase_of_mem j,c.four] at t
    omega
  have sub : ((S.erase z \ M) \ P) ⊆ neighborsIn G S z ∪ M.biUnion U := by
    intro x k
    obtain ⟨r,_⟩ := mem_sdiff.mp k
    obtain ⟨m,out⟩ := mem_sdiff.mp r
    obtain ⟨ne,s⟩ := mem_erase.mp m
    by_cases e : G.Adj z x
    · exact mem_union.mpr (.inl (mem_neighbors.mpr ⟨s,e⟩))
    obtain ⟨a,eq⟩ := card_eq_one.mp (c.single x k)
    have j := singleton_subset_iff.mp (eq.symm.subset.trans (filter_subset _ _))
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,j,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_dual.mpr ⟨s,ne,e⟩,out⟩,eq⟩⟩))
  have n := (card_le_card sub).trans (card_union_le _ _)
  have b := card_biUnion_le_card_mul M U 3 small
  rw [card_sdiff_of_subset c.outside,card_sdiff_of_subset c.centers,c.size,c.four,c.six] at n
  rw [c.four] at b
  omega

def DegreeFour : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S M P : Finset V} {z : V}, Thin G S 7 → z ∈ S →
    (∀ a ∈ M, ¬ G.Adj z a) → Cut G (S.erase z) M P →
    mass G S = 170 → (neighborsIn G S z).card = 4 → False

theorem price [Fintype V] (cover : Through80) (test : DegreeFour) (h : Thin G S 7)
    (i : z ∈ S) (blank : ∀ a ∈ M, ¬ G.Adj z a) (c : Cut G (S.erase z) M P) :
    172 ≤ mass G S := by
  have low := four h i blank c
  have erased := mass_erase G i
  obtain ⟨e,even⟩ := mass_even G S
  by_cases small : mass G (S.erase z) ≤ 160
  · obtain ⟨g,f,r,ok⟩ := cover c small
    exact (no_blank h i r ok).elim
  by_contra! lt
  exact test h i blank c (by omega) (by omega)

end Erdos151.Blank111
