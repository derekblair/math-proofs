import MathProofs.C10StrongClique.Exchange
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! The matching decomposition needed at small degree caps. Add universal
vertices to turn a bound on the matching number into the absence of a
perfect matching. A Tutte violator then supplies a set and a partition
of the remaining vertices, with a budget on half-orders. -/

namespace C10Profile.Barrier
open Finset SimpleGraph

variable {V : Type} {k b : ℕ}

def extend (H : SimpleGraph V) (b : ℕ) : SimpleGraph (V ⊕ Fin b) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inr i, .inr j => i ≠ j
    | _, _ => True
  symm := ⟨by
    intro x y
    cases x <;> cases y
    · exact fun h => H.symm.symm _ _ h
    · exact id
    · exact id
    · exact Ne.symm⟩
  loopless := ⟨by
    intro x
    cases x
    · exact H.loopless.irrefl _
    · exact fun h => h rfl⟩

variable [Fintype V]

theorem no_perfect (H : SimpleGraph V) (small : SmallMatching H k)
    (n : 2*k + b < Fintype.card V) (M : (extend H b).Subgraph) :
    ¬ M.IsPerfectMatching := by
  classical
  intro h
  let idx := Fintype.equivFin V
  let S := (univ : Finset (V × V)).filter fun t =>
    M.Adj (.inl t.1) (.inl t.2) ∧ idx t.1 < idx t.2
  have matched : C8MaxMatching.IsMatching H.Adj S := by
    constructor
    · rintro ⟨x,y⟩ he
      obtain ⟨a,lt⟩ := (mem_filter.mp he).2
      exact ⟨fun e => lt.ne (congrArg idx e),M.adj_sub a⟩
    · rintro ⟨x,y⟩ he ⟨u,v⟩ hf ne
      obtain ⟨a,l⟩ := (mem_filter.mp he).2
      obtain ⟨d,r⟩ := (mem_filter.mp hf).2
      simp only [C8MaxMatching.Apart,ne_eq,Prod.mk.injEq] at ne ⊢
      change idx x < idx y at l
      change idx u < idx v at r
      refine ⟨?_,?_,?_,?_⟩
      · intro e; subst u
        exact ne ⟨rfl,Sum.inl.inj (h.1.eq_of_adj_left a d)⟩
      · intro e; subst v
        have t : y = u := Sum.inl.inj (h.1.eq_of_adj_left a d.symm)
        subst u; exact l.not_ge r.le
      · intro e; subst u
        have t : x = v := Sum.inl.inj (h.1.eq_of_adj_left a.symm d)
        subst v; exact l.not_ge r.le
      · intro e; subst v
        exact ne ⟨Sum.inl.inj (h.1.eq_of_adj_right a d),rfl⟩
  have sz := small _ matched
  let O := univ.filter fun x : V => ∃ i, M.Adj (.inl x) (.inr i)
  have oc : O.card ≤ b := by
    have hit (x : O) : ∃ i, M.Adj (.inl x.val) (.inr i) := (mem_filter.mp x.property).2
    choose f hf using hit
    have inj : Function.Injective f := by
      intro x y eq
      exact Subtype.ext (Sum.inl.inj (h.1.eq_of_adj_right (hf x) (eq.symm ▸ hf y)))
    simpa using Fintype.card_le_of_injective f inj
  have inc : univ ⊆ (S.image Prod.fst ∪ S.image Prod.snd) ∪ O := by
    intro x _
    obtain ⟨y,a,_⟩ := Subgraph.isPerfectMatching_iff.mp h (.inl x)
    cases y with
    | inr i => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,i,a⟩)
    | inl y =>
      apply mem_union_left
      rcases lt_or_gt_of_ne (idx.injective.ne (show x ≠ y from fun e =>
        (M.adj_sub a).ne (congrArg Sum.inl e))) with l|l
      · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,a,l⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_univ _,a.symm,l⟩,rfl⟩)
  have z := (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans sz) (card_image_le.trans sz))) oc))
  rw [card_univ] at z
  omega

/-- Count the disjoint component supports, separating their odd remainders. -/
theorem component_sum (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    2 * (∑ c : G.ConnectedComponent, c.supp.ncard / 2) + G.oddComponents.ncard =
      Fintype.card V := by
  classical
  have card : (∑ c : G.ConnectedComponent, c.supp.ncard) = Fintype.card V := by
    have all := (set_fintype_card_eq_univ_iff _).mpr G.iUnion_connectedComponentSupp
    rw [← all,← Set.toFinset_card,Set.toFinset_iUnion ConnectedComponent.supp,
      card_biUnion (fun x _ y _ hxy => Set.disjoint_toFinset.mpr
        (pairwise_disjoint_supp_connectedComponent _ hxy))]
    simp_rw [← Set.ncard_eq_toFinset_card']
  have odd : G.oddComponents.ncard =
      ∑ c : G.ConnectedComponent, if Odd c.supp.ncard then 1 else 0 := by
    rw [sum_boole,← Set.ncard_coe_finset,coe_filter]
    simp [oddComponents]
  rw [odd,mul_sum,← sum_add_distrib,← card]
  apply sum_congr rfl
  intro c _
  simp only [Nat.odd_iff]
  split <;> omega

theorem decomposition (H : SimpleGraph V) (small : SmallMatching H k) :
    ∃ (R : Finset V) (I : Type) (_ : Fintype I) (F : I → Finset V),
      R.card + (∑ i, (F i).card / 2) ≤ k ∧
      (∀ i, Disjoint R (F i)) ∧
      ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R ∨ ∃ i, x ∈ F i ∧ y ∈ F i := by
  classical
  by_cases few : Fintype.card V ≤ 2*k+1
  · refine ⟨∅,Unit,inferInstance,fun _ => univ,?_,by simp,fun x y _ => .inr (.inr
      ⟨(),mem_univ x,mem_univ y⟩)⟩
    simp; omega
  let b := Fintype.card V - (2*k+2)
  let A := extend H b
  have even : Even (Nat.card (V ⊕ Fin b)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
    exact ⟨Fintype.card V-k-1,by unfold b; omega⟩
  obtain ⟨u,viol⟩ := exists_isTutteViolator (G := A) (no_perfect H small
    (by unfold b; omega)) even
  let M := (⊤ : A.Subgraph).deleteVerts u
  let K := M.coe
  have uv : u.ncard < K.oddComponents.ncard := viol
  have verts : M.verts = uᶜ := by simp [M,Set.compl_eq_univ_sdiff]
  have size : Fintype.card M.verts + u.ncard = Fintype.card V + b := by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq,verts,Set.ncard_compl_add_ncard,
      Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  have sum := component_sum K
  have room : u.ncard + (∑ c : K.ConnectedComponent, c.supp.ncard / 2) ≤ k + b := by
    dsimp only [b] at *
    omega
  have adj {x y : M.verts} (e : A.Adj x y) : K.Adj x y :=
    Subgraph.deleteVerts_adj.mpr ⟨x.property.1,x.property.2,y.property.1,y.property.2,e⟩
  have dummy (i : Fin b) : Sum.inr i ∈ u := by
    by_contra no
    let z : M.verts := ⟨Sum.inr i,Set.mem_univ _,no⟩
    let C := K.connectedComponentMk z
    have eq : C.supp = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      rw [ConnectedComponent.mem_supp_iff]
      by_cases same : x = z
      · rw [same]
      apply ConnectedComponent.connectedComponentMk_eq_of_adj
      apply adj
      have ne : x.val ≠ Sum.inr i := fun e => same (Subtype.ext e)
      change A.Adj x.val (Sum.inr i)
      cases e : x.val with
      | inl v => trivial
      | inr j => exact fun h => ne (e.trans (congrArg Sum.inr h))
    have le := single_le_sum (s := univ) (f := fun c : K.ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (mem_univ C)
    rw [eq,Set.ncard_univ,Nat.card_eq_fintype_card] at le
    unfold b at *; omega
  let R := univ.filter (fun x : V => Sum.inl x ∈ u)
  have rc : R.card + b ≤ u.ncard := by
    let f : (↥R ⊕ Fin b) → u := Sum.elim
      (fun x => ⟨Sum.inl x.val,(mem_filter.mp x.property).2⟩) (fun i => ⟨Sum.inr i,dummy i⟩)
    have inj : Function.Injective f := by
      intro x y e
      cases x <;> cases y <;> simp [f] at e ⊢ <;> exact e
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f inj
  let F (c : K.ConnectedComponent) := univ.filter fun x : V =>
    ∃ v : M.verts, v ∈ c.supp ∧ v.val = Sum.inl x
  have bound (c : K.ConnectedComponent) : (F c).card ≤ c.supp.ncard := by
    have hit (x : F c) : ∃ v : c.supp, v.val.val = Sum.inl x.val := by
      obtain ⟨v,hv,e⟩ := (mem_filter.mp x.property).2
      exact ⟨⟨v,hv⟩,e⟩
    choose f hf using hit
    have inj : Function.Injective f := fun x y h => Subtype.ext
      (Sum.inl.inj ((hf x).symm.trans ((congrArg (fun z : c.supp => z.val.val) h).trans (hf y))))
    simpa only [Fintype.card_coe,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f inj
  refine ⟨R,K.ConnectedComponent,inferInstance,F,?_,?_,?_⟩
  · have l := sum_le_sum (s := univ) (fun i _ => Nat.div_le_div_right (c := 2) (bound i))
    omega
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hi
    obtain ⟨v,_,e⟩ := (mem_filter.mp hi).2
    exact v.property.2 (e.symm ▸ (mem_filter.mp hx).2)
  intro x y xy
  by_cases a : Sum.inl x ∈ u
  · exact .inl (mem_filter.mpr ⟨mem_univ _,a⟩)
  by_cases d : Sum.inl y ∈ u
  · exact .inr (.inl (mem_filter.mpr ⟨mem_univ _,d⟩))
  let v : M.verts := ⟨Sum.inl x,Set.mem_univ _,a⟩
  let w : M.verts := ⟨Sum.inl y,Set.mem_univ _,d⟩
  have same := ConnectedComponent.connectedComponentMk_eq_of_adj (adj (x := v) (y := w) xy)
  exact .inr (.inr ⟨K.connectedComponentMk v,
    mem_filter.mpr ⟨mem_univ _,v,rfl,rfl⟩,mem_filter.mpr ⟨mem_univ _,w,same.symm,rfl⟩⟩)

end C10Profile.Barrier
