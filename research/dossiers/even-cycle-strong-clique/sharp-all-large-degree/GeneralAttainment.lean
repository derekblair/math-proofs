import CoupledCutoffAssembly
set_option maxHeartbeats 0
namespace StrongCliqueWeighted.Hairy
open Finset
abbrev V (n r : ℕ) := Fin n ⊕ (Fin n × Fin r)
def core {n r : ℕ} (i : Fin n) : V n r := Sum.inl i
def leaf {n r : ℕ} (i : Fin n) (j : Fin r) : V n r := Sum.inr (i,j)
def Adj {n r : ℕ} : V n r → V n r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => i.1 = j
  | .inr _, .inr _ => False
instance {n r} (a b : V n r) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance
def graph (n r : ℕ) : SimpleGraph (V n r) where
  Adj := Adj
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp only [Adj] at * <;> tauto⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩
instance (n r : ℕ) : DecidableRel (graph n r).Adj := fun _ _ => inferInstanceAs (Decidable (Adj _ _))

theorem degree_bound (n r : ℕ) (hn : 2 ≤ n) (x : V n r) : (graph n r).degree x ≤ n-1+r := by
  classical
  let G := graph n r
  cases x with
  | inl i =>
    let ce : Fin n ↪ V n r := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
    let pe : Fin r ↪ V n r := ⟨leaf i,fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
    let A := ((univ : Finset (Fin n)).erase i).map ce
    let B := (univ : Finset (Fin r)).map pe
    have inc : G.neighborFinset (core i) ⊆ A ∪ B := by
      intro z hz
      have h := (G.mem_neighborFinset _ _).mp hz
      rcases z with j | ⟨j,v⟩
      · exact mem_union_left _ (mem_map.mpr ⟨j,mem_erase.mpr ⟨h.symm,mem_univ _⟩,rfl⟩)
      · change i=j at h
        subst j
        exact mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    have h := (card_le_card inc).trans (card_union_le A B)
    have ac : A.card = n-1 := by
      dsimp [A]
      rw [card_map,card_erase_of_mem (mem_univ i)]
      simp
    have bc : B.card = r := by simp [B]
    rw [ac,bc] at h
    exact h
  | inr z =>
    have inc : G.neighborFinset (Sum.inr z) ⊆ {core z.1} := by
      intro y hy
      have h := (G.mem_neighborFinset _ _).mp hy
      rcases y with j | q
      · change z.1=j at h
        exact mem_singleton.mpr (congrArg core h.symm)
      · exact h.elim
    have h := card_le_card inc
    rw [card_singleton] at h
    exact h.trans (by omega)


theorem strong (n r : ℕ) : StrongSelection (graph n r) (graph n r) := by
  have hs : ∀ a b c d : V n r, (graph n r).Adj a b → (graph n r).Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d ∨
      (graph n r).Adj a c ∨ (graph n r).Adj a d ∨
      (graph n r).Adj b c ∨ (graph n r).Adj b d := by
    intro a b c d h j
    cases a <;> cases b <;> cases c <;> cases d
    all_goals simp [graph,Adj] at *
    all_goals tauto
  intro a b c d h j h₁ h₂ h₃ h₄
  rcases hs a b c d h j with he | he | he | he | he
  · exact (h₁ he).elim
  · exact (h₂ he).elim
  · exact (h₃ he).elim
  · exact (h₄ he).elim
  · exact he

/-- Every core pair and every private leaf edge is present. -/
theorem card_exact (n r : ℕ) : (graph n r).edgeFinset.card = n.choose 2+n*r := by
  classical
  let f : Fin n → V n r := Sum.inl
  have hf : Function.Injective f := fun _ _ h ↦ Sum.inl.inj h
  let ec : Sym2 (Fin n) ↪ Sym2 (V n r) :=
    ⟨Sym2.map f, Sym2.map.injective hf⟩
  let el : Fin n × Fin r ↪ Sym2 (V n r) :=
    ⟨fun p ↦ s(core p.1,leaf p.1 p.2), by
      intro x y h
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      have hh : a = c ∧ b = d := by simpa [core,leaf,Sym2.eq_iff] using h
      exact Prod.ext hh.1 hh.2⟩
  let C := (internalPairs (Finset.univ : Finset (Fin n))).map ec
  let L := (Finset.univ : Finset (Fin n × Fin r)).map el
  have hC : C ⊆ (graph n r).edgeFinset := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    have hn := (mem_internalPairs.mp hx).2
    induction x using Sym2.ind with
    | h a b =>
      apply SimpleGraph.mem_edgeFinset.mpr
      change a ≠ b
      simpa using hn
  have hL : L ⊆ (graph n r).edgeFinset := by
    intro e he
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_map.mp he
    apply SimpleGraph.mem_edgeFinset.mpr
    rfl
  have hDis : Disjoint C L := by
    apply Finset.disjoint_left.mpr
    intro e heC heL
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp heC
    obtain ⟨⟨a,b⟩,_,h⟩ := Finset.mem_map.mp heL
    induction x using Sym2.ind with
    | h c d =>
      change s(core a,leaf a b) = s(core c,core d) at h
      simp [core,leaf,Sym2.eq_iff] at h
  have hsplit : (graph n r).edgeFinset = C ∪ L := by
    apply Finset.Subset.antisymm ?_ (Finset.union_subset hC hL)
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hadj := SimpleGraph.mem_edgeFinset.mp he
      rcases x with a | ⟨a,b⟩ <;> rcases y with c | ⟨c,d⟩
      · apply Finset.mem_union_left
        refine Finset.mem_map.mpr ⟨s(a,c),?_,rfl⟩
        apply mem_internalPairs.mpr
        exact ⟨by simp,by simpa using (show a ≠ c from hadj)⟩
      · change a = c at hadj
        subst c
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(a,d),Finset.mem_univ _,rfl⟩)
      · change a = c at hadj
        subst c
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(a,b),Finset.mem_univ _,Sym2.eq_swap⟩)
      · exact hadj.elim
  rw [hsplit,Finset.card_union_of_disjoint hDis]
  have hc : C.card = n.choose 2 := by simp [C,internalPairs_card]
  have hl : L.card = n*r := by simp [L,Fintype.card_prod]
  rw [hc,hl]

theorem no_core_plus_one_cycle (m r : ℕ) :
    ¬ ∃ x : V (m+2) r, ∃ p : (graph (m+2) r).Walk x x,
      p.IsCycle ∧ p.length = m+3 := by
  intro hcy
  obtain ⟨⟨f,hf⟩,inj⟩ :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < m+3)).mpr hcy
  have is_core (i : Fin (m+3)) : ∃ j : Fin (m+2), f i = core j := by
    cases hi : f i with
    | inl j => exact ⟨j,rfl⟩
    | inr p =>
      have unique (x : V (m+2) r) (hx : (graph (m+2) r).Adj (Sum.inr p) x) :
          x = core p.1 := by
        cases x with
        | inl a => exact congrArg core (show p.1 = a from hx).symm
        | inr a => exact hx.elim
      have hd : ((SimpleGraph.cycleGraph (m+3)).neighborFinset i).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        have ha' := hf ((SimpleGraph.cycleGraph (m+3)).mem_neighborFinset i a |>.mp ha)
        have hb' := hf ((SimpleGraph.cycleGraph (m+3)).mem_neighborFinset i b |>.mp hb)
        rw [hi] at ha' hb'
        exact inj ((unique _ ha').trans (unique _ hb').symm)
      change (SimpleGraph.cycleGraph (m+3)).degree i ≤ 1 at hd
      rw [SimpleGraph.cycleGraph_degree_three_le] at hd
      omega
  choose g hg using is_core
  have gi : Function.Injective g := by
    intro a b e
    apply inj
    change f a = f b
    rw [hg,hg,e]
  have h := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at h
  omega

theorem no_cycle_of_length_core_succ (n r : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ x : V n r, ∃ p : (graph n r).Walk x x, p.IsCycle ∧ p.length = n+1 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  simpa [Nat.add_assoc] using no_core_plus_one_cycle m r

theorem attaining_graph (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2*k-2 ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ := by
  dsimp only
  let n := 2*k-1
  let r := Δ-(n-1)
  change (∀ v, (graph n r).degree v ≤ Δ) ∧ StrongSelection (graph n r) (graph n r) ∧
    (¬ ∃ x : V n r, ∃ p : (graph n r).Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
    (graph n r).edgeFinset.card+n.choose 2 = n*Δ
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hr : n-1+r = Δ := by dsimp [r,n]; omega
  refine ⟨fun v ↦ (degree_bound n r hn v).trans (by omega), strong n r,?_,?_⟩
  · have he : n+1 = 2*k := by dsimp [n]; omega
    simpa only [he] using no_cycle_of_length_core_succ n r hn
  · rw [card_exact,← hr,Nat.mul_add]
    have hh := int_two_choose_two n
    have hh' : (2*n.choose 2 : ℤ) = (n : ℤ)*((n-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (show 1 ≤ n by omega)]
      simpa using hh
    have hh'' : 2*n.choose 2 = n*(n-1) := by exact_mod_cast hh'
    omega

#print axioms attaining_graph
end StrongCliqueWeighted.Hairy
