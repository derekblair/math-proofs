import HeavyCore

namespace StrongCliqueWeighted

variable {W : Type*}

/-- Vertex-disjointness of two undirected edge candidates. It also applies
to pairs not known to be graph edges. -/
def EdgeSeparate (e f : Sym2 W) : Prop := ∀ x ∈ e, x ∉ f

theorem edgeSeparate_symm {e f : Sym2 W} (h : EdgeSeparate e f) : EdgeSeparate f e :=
  fun x hx hy ↦ h x hy hx

theorem edgeSeparate_ne {e f : Sym2 W} (h : EdgeSeparate e f) : e ≠ f := by
  intro he
  subst f
  induction e using Sym2.ind with
  | h a b =>
    have hmem : a ∈ s(a,b) := by simp
    exact h a hmem hmem

theorem edgeSeparate_pair {a b c d : W}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    EdgeSeparate s(a,b) s(c,d) := by
  intro x hx hy
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

/-- A finite undirected edge set, all in H, with no shared vertices. -/
def EdgeMatching (H : SimpleGraph W) (M : Finset (Sym2 W)) : Prop :=
  (∀ e ∈ M, e ∈ H.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → EdgeSeparate e f

def MaxEdgeMatching (H : SimpleGraph W) (M : Finset (Sym2 W)) : Prop :=
  EdgeMatching H M ∧ ∀ N : Finset (Sym2 W), EdgeMatching H N → N.card ≤ M.card

def FreeOf (M : Finset (Sym2 W)) (u : W) : Prop := ∀ e ∈ M, u ∉ e

theorem matching_union [DecidableEq W] (H : SimpleGraph W) (M N : Finset (Sym2 W))
    (hM : EdgeMatching H M) (hN : EdgeMatching H N)
    (hsep : ∀ e ∈ M, ∀ f ∈ N, EdgeSeparate e f) :
    EdgeMatching H (M ∪ N) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hM.1 e he
    · exact hN.1 e he
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he | he <;>
      rcases Finset.mem_union.mp hf with hf | hf
    · exact hM.2 e he f hf hne
    · exact hsep e he f hf
    · exact edgeSeparate_symm (hsep f hf e he)
    · exact hN.2 e he f hf hne

theorem matching_mono (H : SimpleGraph W) {M N : Finset (Sym2 W)}
    (hM : EdgeMatching H M) (hsub : N ⊆ M) : EdgeMatching H N :=
  ⟨fun e he ↦ hM.1 e (hsub he), fun e he f hf hne ↦ hM.2 e (hsub he) f (hsub hf) hne⟩

/-- Local edge replacement cannot increase a maximum matching. -/
theorem replace_maximum_matching [DecidableEq W] (H : SimpleGraph W)
    (M remove add : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (hrem : remove ⊆ M) (ha : EdgeMatching H add)
    (hn : ∀ e ∈ M \ remove, ∀ f ∈ add, EdgeSeparate e f) :
    add.card ≤ remove.card := by
  have hm : EdgeMatching H (M \ remove) :=
    matching_mono H hM.1 (fun _ he ↦ (Finset.mem_sdiff.mp he).1)
  have hN := hM.2 ((M \ remove) ∪ add) (matching_union H _ _ hm ha hn)
  have hDis : Disjoint (M \ remove) add := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact edgeSeparate_ne (hn e he e he') rfl
  rw [Finset.card_union_of_disjoint hDis, Finset.card_sdiff_of_subset hrem] at hN
  have hle := Finset.card_le_card hrem
  omega

theorem singleMatching [DecidableEq W] {H : SimpleGraph W} {a b : W} (h : H.Adj a b) :
    EdgeMatching H {s(a,b)} := by
  constructor
  · intro e he
    rw [Finset.mem_singleton.mp he]
    exact h
  · intro e he f hf hef
    exact (hef ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm)).elim

theorem free_not_selected [DecidableEq W] (H : SimpleGraph W) (M : Finset (Sym2 W))
    (hM : MaxEdgeMatching H M) {a b : W} (ha : FreeOf M a) (hb : FreeOf M b) :
    ¬H.Adj a b := by
  intro hab
  have h := replace_maximum_matching H M ∅ {s(a,b)} hM (Finset.empty_subset _) (singleMatching hab) (by
    intro e he f hf x hx hx'
    rw [Finset.mem_singleton.mp hf] at hx'
    have him : e ∈ M := (Finset.mem_sdiff.mp he).1
    rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact ha e him hx
    · exact hb e him hx)
  simp at h

theorem free_ne_mem [DecidableEq W] {M : Finset (Sym2 W)} {a b : W}
    (ha : FreeOf M a) {e : Sym2 W} (he : e ∈ M) (hb : b ∈ e) : a ≠ b := by
  intro h
  exact ha e he (h.symm ▸ hb)

theorem edgeSeparate_from_endpoints {a b : W} {e : Sym2 W}
    (ha : a ∉ e) (hb : b ∉ e) : EdgeSeparate e s(a,b) := by
  intro z hz h
  rcases Sym2.mem_iff.mp h with rfl | rfl
  · exact ha hz
  · exact hb hz

theorem doubleMatching [DecidableEq W] (H : SimpleGraph W)
    {a b c d : W} (h₁ : H.Adj a b) (h₂ : H.Adj c d)
    (hsep : EdgeSeparate s(a,b) s(c,d)) :
    EdgeMatching H {s(a,b),s(c,d)} := by
  have h := matching_union H {s(a,b)} {s(c,d)} (singleMatching h₁) (singleMatching h₂) (by
    intro e he f hf
    rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf]
    exact hsep)
  simpa using h

/-- Two distinct unmatched neighbors of opposite endpoints of one
matched edge would give a length-three augmenting path. -/
theorem no_three_augment [DecidableEq W] (H : SimpleGraph W)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    {a b x y : W} (hab : s(a,b) ∈ M) (hx : FreeOf M x) (hy : FreeOf M y)
    (hax : H.Adj a x) (hby : H.Adj b y) :
    x = y := by
  by_contra hxy
  have ha : a ∈ s(a,b) := by simp
  have hb : b ∈ s(a,b) := by simp
  have hab' : H.Adj a b := hM.1.1 _ hab
  have hSep : EdgeSeparate s(a,x) s(b,y) :=
    edgeSeparate_pair hab'.ne (free_ne_mem hy hab ha).symm (free_ne_mem hx hab hb) hxy
  have h := replace_maximum_matching H M {s(a,b)} {s(a,x),s(b,y)}
    hM (by simpa using hab) (doubleMatching H hax hby hSep) (by
      intro e he f hf
      have he' := Finset.mem_sdiff.mp he
      have hne : s(a,b) ≠ e := fun eq ↦ he'.2 (by simp [eq])
      have hs := hM.1.2 _ hab _ he'.1 hne
      rcases Finset.mem_insert.mp hf with rfl | hmem
      · exact edgeSeparate_from_endpoints (hs _ ha) (hx _ he'.1)
      · have heq := Finset.mem_singleton.mp hmem
        rw [heq]
        exact edgeSeparate_from_endpoints (hs _ hb) (hy _ he'.1))
  simp [edgeSeparate_ne hSep] at h

theorem tripleMatching [DecidableEq W] (H : SimpleGraph W)
    {a b c d x y : W} (hab : H.Adj a b) (hcd : H.Adj c d) (hxy : H.Adj x y)
    (h12 : EdgeSeparate s(a,b) s(c,d)) (h13 : EdgeSeparate s(a,b) s(x,y))
    (h23 : EdgeSeparate s(c,d) s(x,y)) :
    EdgeMatching H {s(a,b),s(c,d),s(x,y)} := by
  have h := matching_union H {s(a,b),s(c,d)} {s(x,y)}
    (doubleMatching H hab hcd h12) (singleMatching hxy) (by
      intro e he f hf
      rw [Finset.mem_singleton.mp hf]
      rcases Finset.mem_insert.mp he with rfl | he
      · exact h13
      · rw [Finset.mem_singleton.mp he]
        exact h23)
  simpa [Finset.insert_union] using h

/-- A selected edge joining the partners of two matched vertices
cannot coexist with distinct free neighbors of those vertices. -/
theorem no_five_augment [DecidableEq W] (H : SimpleGraph W)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    {a b c d x y : W} (hab : s(a,b) ∈ M) (hcd : s(c,d) ∈ M)
    (hneq : s(a,b) ≠ s(c,d)) (hx : FreeOf M x) (hy : FreeOf M y)
    (hax : H.Adj a x) (hbd : H.Adj b d) (hcy : H.Adj c y) :
    x = y := by
  by_contra hxy
  have ha : a ∈ s(a,b) := by simp
  have hb : b ∈ s(a,b) := by simp
  have hc : c ∈ s(c,d) := by simp
  have hd : d ∈ s(c,d) := by simp
  have hab' : H.Adj a b := hM.1.1 _ hab
  have hcd' : H.Adj c d := hM.1.1 _ hcd
  have hs := hM.1.2 _ hab _ hcd hneq
  have hac : a ≠ c := fun h ↦ hs a ha (h.symm ▸ hc)
  have had : a ≠ d := fun h ↦ hs a ha (h.symm ▸ hd)
  have hbc : b ≠ c := fun h ↦ hs b hb (h.symm ▸ hc)
  have h12 : EdgeSeparate s(a,x) s(b,d) :=
    edgeSeparate_pair hab'.ne had (free_ne_mem hx hab hb) (free_ne_mem hx hcd hd)
  have h13 : EdgeSeparate s(a,x) s(c,y) :=
    edgeSeparate_pair hac (free_ne_mem hy hab ha).symm (free_ne_mem hx hcd hc) hxy
  have h23 : EdgeSeparate s(b,d) s(c,y) :=
    edgeSeparate_pair hbc (free_ne_mem hy hab hb).symm hcd'.ne.symm (free_ne_mem hy hcd hd).symm
  have h := replace_maximum_matching H M {s(a,b),s(c,d)} {s(a,x),s(b,d),s(c,y)}
    hM (by intro e he; rcases Finset.mem_insert.mp he with rfl | hh; exact hab; exact (Finset.mem_singleton.mp hh).symm ▸ hcd) (tripleMatching H hax hbd hcy h12 h13 h23) (by
      intro e he f hf
      have he' := Finset.mem_sdiff.mp he
      have hne1 : s(a,b) ≠ e := fun eq ↦ he'.2 (by simp [← eq])
      have hne2 : s(c,d) ≠ e := fun eq ↦ he'.2 (by simp [← eq])
      have hs1 := hM.1.2 _ hab _ he'.1 hne1
      have hs2 := hM.1.2 _ hcd _ he'.1 hne2
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact edgeSeparate_from_endpoints (hs1 _ ha) (hx _ he'.1)
      · rcases Finset.mem_insert.mp hf' with rfl | hf''
        · exact edgeSeparate_from_endpoints (hs1 _ hb) (hs2 _ hd)
        · rw [Finset.mem_singleton.mp hf'']
          exact edgeSeparate_from_endpoints (hs2 _ hc) (hy _ he'.1))
  simp [hneq,edgeSeparate_ne h12,edgeSeparate_ne h13,edgeSeparate_ne h23] at h

#print axioms replace_maximum_matching
#print axioms free_not_selected
#print axioms no_three_augment
#print axioms no_five_augment

end StrongCliqueWeighted
