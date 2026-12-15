import MathProofs.ProjectiveNine.Valence

namespace ProjectiveNine.Obstruction
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V] {M : Frame F V}
  (o : Obstruction M)
include o

theorem block_sum [Fintype V] :
    Fintype.card V = ∑ s : M.Node, s.val.card := by
  have e := sum_fiberwise univ M.node (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,card_univ] at e
  rw [← e]
  apply sum_congr rfl
  intro s _
  congr 1
  ext x
  simp [o.mem]

theorem triangles [Fintype F] [Fintype V] :
    (univ.filter fun f => (M.rim f).card = 3).card =
      (univ.filter fun s : M.Node => s.val.card = 3).card := by
  apply card_bij (fun f h => (⟨M.rim f,.inr ⟨f,(mem_filter.mp h).2,rfl⟩⟩ : M.Node))
  · intro f h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro f hf g hg e
    have r : M.rim f = M.rim g := congrArg Subtype.val e
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M.rim f).card by rw [(mem_filter.mp hf).2]; decide)
    exact o.separate (mem_filter.mp hf).2 (mem_filter.mp hg).2 hx (r ▸ hx)
  · intro s h
    rcases s.property with ⟨x,_,e⟩|⟨f,k,e⟩
    · simp [e] at h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,k⟩,Subtype.ext e.symm⟩

theorem euler [Fintype F] [Fintype V] (g : Fintype.card V + 2 = 2 * Fintype.card F) :
    Fintype.card M.Node + 2 = 2 * Fintype.card M.Kept := by
  have split := card_filter_add_card_filter_not (s := univ) (fun f => (M.rim f).card = 3)
  have k : Fintype.card M.Kept = (univ.filter fun f => ¬ (M.rim f).card = 3).card :=
    Fintype.card_subtype _
  rw [card_univ,o.triangles] at split
  have hit (s : M.Node) : s.val.card = 1 + 2 * (if s.val.card = 3 then 1 else 0) := by
    rcases M.either s with r|r <;> simp [r]
  rw [o.block_sum] at g
  rw [sum_congr (s₂ := univ) rfl (fun s _ => hit s)] at g
  rw [sum_add_distrib,← mul_sum,← card_filter] at g
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,card_univ] at g
  omega

theorem singles [Fintype V] : M.singletons.card ≤ M.unmarked.card := by
  classical
  have sub : M.singletons ⊆ M.unmarked.image M.node := by
    intro s h
    have t := (mem_filter.mp h).2
    rcases s.property with ⟨x,k,e⟩|⟨f,k,e⟩
    · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,k⟩,o.mem.mp (by simp [e])⟩
    · simp [e,k] at t
  exact (card_le_card sub).trans card_image_le

theorem noBare [Fintype F] [Fintype V] (f : M.Kept) (h : (o.core.rim f).card = 3) :
    countU M.singletons (o.core.rim f) ≠ 3 := by
  change (M.border f).card = 3 at h
  intro q
  have sub : M.border f ⊆ M.singletons := by
    have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := M.border f) (s₂ := M.singletons))
      (by unfold countU at q; change (M.border f ∩ M.singletons).card = 3 at q; omega)
    exact e ▸ inter_subset_right
  have b := o.budget f
  have u := o.long f
  rw [sum_congr (s₂ := M.border f) (g := fun _ => (1 : ℕ)) rfl
      (fun x hx => ite_eq_left ((mem_filter.mp (sub hx)).2))] at b
  simp [h] at b
  omega

/-- Actual external edges, with all attachment requirements derived. -/
noncomputable def collapse [Fintype F] [Fintype V] :
    Collapse M.Adj o.core.Adj M.singletons where
  proj := M.node
  sym := M.symm
  ne := fun h => h.1
  plain := by
    intro a b h eq
    have x := M.belongs a
    have y := o.mem.mpr eq.symm
    obtain ⟨w,e⟩ := card_eq_one.mp (mem_filter.mp h).2
    simp [e] at x y
    exact x.trans y.symm
  connect := by
    rintro x y ⟨n,f,g,d,a,b,c,h⟩
    obtain ⟨v,w,r,t,u,_⟩ := o.liftEdge n d a b c h
    exact ⟨v,w,r,t,u⟩
  ports := by
    rintro a _ p q n _ e r b c h rfl
    rcases (M.node a).property with ⟨x,_,s⟩|⟨f,t,s⟩
    · simp [Frame.singletons,s] at n
    have z := M.belongs a
    rw [s] at z
    exact h (congrArg M.node (o.exit z t e r b c))
  triangle := by
    intro a b _ eq n
    have l := M.belongs a
    have r := o.mem.mpr eq.symm
    obtain ⟨f,t,s⟩ := M.internal l r n
    rw [s] at l r
    obtain ⟨c,d,e,u,_⟩ := M.third n l r t
    exact ⟨M.triangle t l r n,c,o.mem.mp (s.symm ▸ u),d,e,
      M.triangle t l u d.symm,M.triangle t u r e⟩

theorem reduce [Fintype F] [Fintype V] (h : Fintype.card V + 2 = 2 * Fintype.card F)
    (few : M.unmarked.card ≤ 9) : ∃ s : Survey M.Kept M.Node, Sound s := by
  have u := o.singles.trans few
  exact (o.collapse.restrictions o.connected o.no u).accounts (o.euler h) u o.noBare

end ProjectiveNine.Obstruction
