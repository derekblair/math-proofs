import MathProofs.TomarPencil.CompletionRule

/-! Each direction partitions the nine symbols into three triples. If a
marked triple is a line, its three intersection sizes are 3,0,0 in
that direction and 1,1,1 in every other direction. Otherwise some
direction realizes all three residues. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable {S : T.Skeleton} {U Y : Finset P} {a b : P} {l m : L}

def Straight (S : T.Skeleton) (Y U : Finset P) (a : P) : Prop :=
  a ∈ S.axisPts ∧ ∃ l ∈ S.bundle U a, S.weight Y l = 3

theorem full_iff (A : T.Subarray S.extra Y) (u : U ∈ S.cols)
    (a₀ : a ∈ S.axisPts) (hl : l ∈ S.bundle U a) :
    S.weight Y l = 3 ↔ U ∩ Y ⊆ S.block l := by
  rw [weight,S.meet_in u a₀ hl]
  have e := A.three _ (mem_erase.mp u).2 (mem_erase.mp u).1
  refine ⟨fun h => inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right ?_),
    fun s => by rw [inter_eq_right.mpr s,e]⟩
  exact le_of_eq (e.trans h.symm)

theorem any_block (u : U ∈ S.cols) (ha : a ∈ S.axisPts) :
    ∃ l, l ∈ S.bundle U a :=
  card_pos.mp (by rw [S.bundle_card u ha]; decide)

def cost (a b : P) : ℕ := if a = b then 0 else 1

theorem cost_le (a b : P) : cost a b ≤ 1 := by unfold cost; split <;> decide

theorem Straight.mod_three (f : S.Straight Y U a) (A : T.Subarray S.extra Y)
    (u : U ∈ S.cols) (hb : b ∈ S.axisPts) (hm : m ∈ S.bundle U b) :
    S.weight Y m % 3 = cost a b := by
  obtain ⟨ha,l,hl,k⟩ := f
  have sub := (full_iff A u ha hl).mp k
  by_cases e : a = b
  · subst b
    rw [show cost a a = 0 by simp [cost]]
    by_cases t : m = l
    · rw [t,k]; decide
    have d : Disjoint (S.block m) (U ∩ Y) := by
      apply disjoint_left.mpr
      intro x i j
      exact t ((S.through u ha (mem_inter.mp j).1).unique ⟨hm,i⟩ ⟨hl,sub j⟩)
    rw [weight,S.meet_in u ha hm,disjoint_iff_inter_eq_empty.mp d,card_empty]
    decide
  have bound (s) (hs : s ∈ S.bundle U b) : S.weight Y s ≤ 1 := by
    rw [weight,S.meet_in u hb hs]
    by_contra! h
    have i := S.in_bundle u ha hl
    have j := S.in_bundle u hb hs
    have w : s = l := S.unique j.1 i.1 (lt_of_lt_of_le h
      (card_le_card (inter_subset_inter (Subset.refl _) sub)))
    have d := j.2.2.1
    rw [w,i.2.2.1] at d
    exact e (singleton_inj.mp d)
  have t : S.weight Y m = 1 := by
    by_contra n
    have w := sum_lt_sum bound ⟨m,hm,lt_of_le_of_ne (bound m hm) n⟩
    rw [S.bundle_sum A u hb,sum_const,S.bundle_card u hb] at w
    contradiction
  simp [cost,e,t]

theorem crooked (A : T.Subarray S.extra Y) (u : U ∈ S.cols)
    (n : ¬ ∃ a, S.Straight Y U a) :
    ∃ a ∈ S.axisPts, ∀ k : ℕ, k ≤ 2 → ∃ l ∈ S.bundle U a, S.weight Y l = k := by
  obtain ⟨x,y,z,xy,_,_,h⟩ := card_eq_three.mp (A.three _ (mem_erase.mp u).2 (mem_erase.mp u).1)
  have i : x ∈ U ∩ Y := by simp [h]
  have j : y ∈ U ∩ Y := by simp [h]
  have xx := S.subset u (mem_inter.mp i).1
  have yy := S.subset u (mem_inter.mp j).1
  obtain ⟨l,⟨hl,s,t⟩,_⟩ := S.join _ (mem_sdiff.mp xx).1 _ (mem_sdiff.mp yy).1 xy
  have ne : l ≠ S.axis := by rintro rfl; exact (mem_sdiff.mp xx).2 s
  have lo : 1 < (S.block l ∩ U).card := one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨s,(mem_inter.mp i).1⟩,y,mem_inter.mpr ⟨t,(mem_inter.mp j).1⟩,xy⟩
  have nr : l ∉ T.rows := by
    intro r
    rw [S.row_hit r (mem_erase.mp u).2 (mem_erase.mp u).1] at lo
    contradiction
  obtain ⟨a,hb⟩ := card_pos.mp (show 0 < (S.block l ∩ S.axisPts).card by
    unfold axisPts; rw [S.meets hl ne nr]; decide)
  obtain ⟨b,ha⟩ := mem_inter.mp hb
  have f : l ∈ S.bundle U a := mem_filter.mpr ⟨hl,ne,b,x,mem_inter.mpr ⟨s,(mem_inter.mp i).1⟩⟩
  have d : 1 < S.weight Y l := by
    rw [weight,S.meet_in u ha f]
    exact one_lt_card.mpr ⟨x,mem_inter.mpr ⟨s,i⟩,y,mem_inter.mpr ⟨t,j⟩,xy⟩
  have nt : S.weight Y l ≠ 3 := fun k => n ⟨a,ha,l,f,k⟩
  obtain ⟨r,v,w,p,q,g,e⟩ := card_eq_three.mp (S.bundle_card u ha)
  have sum := S.bundle_sum A u ha
  rw [e,sum_insert (by simp [p,q]),sum_insert (by simp [g]),sum_singleton] at sum
  rw [e,mem_insert,mem_insert,mem_singleton] at f
  refine ⟨a,ha,?_⟩
  intro k hk
  by_contra! neg
  have r₁ := neg r (by simp [e])
  have r₂ := neg v (by simp [e])
  have r₃ := neg w (by simp [e])
  rcases f with rfl|rfl|rfl <;> omega

end TomarPencil.TD.Skeleton
