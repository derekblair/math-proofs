import MathProofs.Erdos151.Uncolored

/-! The two-anchor construction for every order at least 65. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {x y : V}

omit [Fintype V] in
theorem Legal.trim {A R S : Finset V} (legal : Legal G A R) (s : S ⊆ R) :
    Legal G A S := by
  have sub : A ∪ S ⊆ A ∪ R := union_subset_union (Subset.refl _) s
  exact ⟨Disjoint.mono_right s legal.1,fun a ha =>
    ⟨fun _ h => (legal.2 a ha).1 _ (sub h),
      (legal.2 a ha).2.subset (filter_subset_filter _ sub)⟩⟩

theorem Core.other_common (core : Core G F) (e : F.Adj x y) (except : V) :
    ∃ z, F.Adj x z ∧ F.Adj y z ∧ z ≠ except := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (core.codegree_two e)
  by_cases h : a = except
  · exact ⟨b,(mem_filter.mp hb).2.1,(mem_filter.mp hb).2.2,(fun eq => ne (h.trans eq.symm))⟩
  · exact ⟨a,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,h⟩

/-- At least three neighbors of any retained core neighbor z disappear,
namely the anchor x and two distinct common neighbors of x and z. -/
theorem protected_degree {A S : Finset V} {z : V} (core : Core G F)
    (bounded : Bounded G) (a : x ∈ A) (legal : Legal G A S) (keep : z ∈ S)
    (edge : F.Adj x z) : (neighborsIn G S z).card ≤ 9 := by
  obtain ⟨u,xu,zu,_⟩ := core.other_common edge x
  obtain ⟨v,xv,zv,vu⟩ := core.other_common edge u
  have out {w : V} (xw : F.Adj x w) (zw : F.Adj z w) : w ∉ S := by
    intro h
    exact (legal.2 x a).2
      (mem_neighbors.mpr ⟨mem_union.mpr (.inr keep),core.1 edge⟩)
      (mem_neighbors.mpr ⟨mem_union.mpr (.inr h),core.1 xw⟩) (core.1 zw)
  have dis : Disjoint {x,u,v} (neighborsIn G S z) := by
    apply disjoint_left.mpr
    intro w hw h
    have insideS := (mem_neighbors.mp h).1
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact disjoint_left.mp legal.1 a insideS
    · exact out xu zu insideS
    · exact out xv zv insideS
  have sub : ({x,u,v} : Finset V) ∪ neighborsIn G S z ⊆ neighborsIn G univ z :=
    union_subset (by simp [insert_subset_iff,singleton_subset_iff,mem_neighbors,core.1 edge.symm,core.1 zu,core.1 zv])
      (filter_subset_filter _ (subset_univ _))
  have h := (card_le_card sub).trans (bounded z)
  rw [card_union_of_disjoint dis,triple_card xu.ne xv.ne vu.symm] at h
  omega

/-- Restrict the original routes to residuals of size at most 49. -/
def ShortPlan (G F : SimpleGraph V) : Prop :=
  ∃ (A R : Finset V) (k : ℕ), Legal G A R ∧ A.card + k = 13 ∧ Route G F R k ∧ R.card ≤ 49

def Affordable (G : SimpleGraph V) (x y : V) : Prop :=
  48 + (neighborsIn G univ x).card + (neighborsIn G univ y).card ≤
    Fintype.card V + codegree G x y + 4

theorem common_count (G : SimpleGraph V) (x y : V) :
    codegree G x y = (neighborsIn G univ x ∩ neighborsIn G univ y).card := by
  unfold codegree
  congr 1
  ext z
  simp [mem_neighbors]

theorem Core.host_codegree (core : Core G F) (x y : V) :
    codegree F x y ≤ codegree G x y := by
  rw [common_count G]
  exact card_le_card (common_subset core (fun _ _ _ => mem_univ _) x y)

theorem trim_pair (core : Core G F) (hk : G.CliqueFree 4) (bounded : Bounded G)
    (e : F.Adj x y) {S : Finset V} (l : Legal G {x,y} S) (sz : 48 ≤ S.card)
    {z : V} (hz : z ∈ S) (f : F.Adj x z) :
    ∃ A R : Finset V, Legal G A R ∧ A.card + 11 = 13 ∧ Route G F R 11 ∧ R.card = 48 := by
  have supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
  obtain ⟨R,keepz,s,nr⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hz) (by simp : ({z} : Finset V).card ≤ 48) sz
  have l' := l.trim s
  have h := core.lone_bound hk f.symm (subset_univ R) supp
  have dz := bounded z
  have zr := singleton_subset_iff.mp keepz
  exact ⟨{x,y},R,l',by simp [e.ne],Route.protected48 nr z zr
    (protected_degree core bounded (mem_insert_self _ _) l' zr f) (by omega),nr⟩

theorem plan_of_pair (core : Core G F) (hk : G.CliqueFree 4) (bounded : Bounded G)
    (e : F.Adj x y) (budget : Affordable G x y) :
    ∃ A R : Finset V, Legal G A R ∧ A.card + 11 = 13 ∧ Route G F R 11 ∧ R.card = 48 := by
  have supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
  unfold Affordable at budget
  rw [common_count] at budget
  obtain ⟨S,_,l,h,z,hz,f⟩ := two_anchors core hk supp e
  rw [card_univ] at h
  have sz : 48 ≤ S.card := by omega
  exact trim_pair core hk bounded e l sz hz f

theorem pair_later (core : Core G F) (hk : G.CliqueFree 4) (bounded : Bounded G)
    (n : 65 ≤ Fintype.card V) :
    ∃ A R : Finset V, Legal G A R ∧ A.card + 11 = 13 ∧ Route G F R 11 ∧ R.card = 48 := by
  obtain ⟨x,y,e,c⟩ := core.thick
  have big := c.trans (core.host_codegree x y)
  have a := bounded x
  have b := bounded y
  apply plan_of_pair core hk bounded e
  unfold Affordable
  omega

theorem plan_later (core : Core G F) (hk : G.CliqueFree 4) (bounded : Bounded G)
    (n : 65 ≤ Fintype.card V) : Plan G F := by
  obtain ⟨A,R,l,b,r,_⟩ := pair_later core hk bounded n
  exact ⟨A,R,11,l,b,r⟩

end Erdos151
