import DenseBlockReturn

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

/-- A complement with local degree at most one already suffices for an
unweighted path through all but one root, with any two prescribed ends. -/
theorem thin_complement_path_omit_one (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : Finset W) (hI : 6 ≤ I.card)
    (hThin : ∀ a ∈ I, (I.filter ((Gᶜ).Adj a)).card ≤ 1)
    (x : W) (hx : x ∈ I) (y : W) (hy : y ∈ I) (hxy : x ≠ y) :
    ∃ p : List W, PathDensity.InSetPath G.Adj I p ∧
      p.length+1=I.card ∧ p.head?=some x ∧ p.getLast?=some y := by
  classical
  let U := I \ {x,y}
  have hU : 0 < U.card := by
    have hsub : I ⊆ U ∪ {x,y} := by
      intro a ha
      by_cases hm : a ∈ ({x,y} : Finset W)
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hm⟩)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le U {x,y})
    have hTwo : ({x,y} : Finset W).card = 2 := by simp [hxy]
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hU
  obtain ⟨hzI,hzne⟩ := Finset.mem_sdiff.mp hz
  let T := I.erase z
  have hTC : T.card+1 = I.card := by
    have h := Finset.card_erase_of_mem hzI
    change T.card = I.card-1 at h
    omega
  have hTS : T ⊆ I := Finset.erase_subset _ _
  have hxT : x ∈ T := Finset.mem_erase.mpr ⟨fun he ↦ hzne (by simp [he]),hx⟩
  have hyT : y ∈ T := Finset.mem_erase.mpr ⟨fun he ↦ hzne (by simp [he]),hy⟩
  have hDeg (a : W) (ha : a ∈ T) : T.card ≤ (T.filter (G.Adj a)).card+2 := by
    have hSub : T ⊆ (T.filter (G.Adj a)) ∪ (insert a (I.filter ((Gᶜ).Adj a))) := by
      intro b hb
      by_cases hab : G.Adj a b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hab⟩)
      apply Finset.mem_union_right
      by_cases he : a = b
      · subst b
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hTS hb,(SimpleGraph.compl_adj G a b).mpr ⟨he,hab⟩⟩)
    have hC := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have hIns := Finset.card_insert_le a (I.filter ((Gᶜ).Adj a))
    have hD := hThin a (hTS ha)
    omega
  obtain ⟨p,hp,hl,hph,hpl⟩ := PathDensity.spanning_path_prescribed_of_degree G.Adj
    (fun _ _ h ↦ h.symm) (fun a h ↦ G.irrefl h) T x y hxT hyT hxy (by
      intro a ha b hb _ _
      have h₁ := hDeg a ha
      have h₂ := hDeg b hb
      omega)
  exact ⟨p,⟨hp.1,hp.2.1,fun a ha ↦ hTS (hp.2.2 a ha)⟩,by omega,hph,hpl⟩

/-- Two missing neighbors at one heavy root would form a forbidden
three-vertex complement path when the deficit is one. -/
theorem single_deficit_thin_core (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (I Z : Finset W) (k : ℕ) (hk : 3 ≤ k)
    (hI : I.card+1 = 2*k-1) (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    ∀ a ∈ I, (I.filter ((Gᶜ).Adj a)).card ≤ 1 := by
  classical
  intro a ha
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hbI,hab⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcI,hac⟩ := Finset.mem_filter.mp hc
  by_contra hbc
  have hn₁ : a ≠ b := hab.ne
  have hn₂ : a ≠ c := hac.ne
  let p : List {x : W // x ∈ I} := [⟨b,hbI⟩,⟨a,ha⟩,⟨c,hcI⟩]
  have hn : p.Nodup := by simp [p,hn₁,hn₂,hbc,Ne.symm hn₁]
  have hchain : p.IsChain (fun a b ↦ ¬G.Adj a.val b.val) := by
    have h₁ := (SimpleGraph.compl_adj G b a).mp hab.symm
    have h₂ := (SimpleGraph.compl_adj G a c).mp hac
    simp [p,List.isChain_cons_cons,h₁.2,h₂.2]
  have hbad := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k hk
    (by omega) (by omega) hIZ hheavy hno p hn hchain
  simp [p] at hbad
  omega

#print axioms thin_complement_path_omit_one
#print axioms single_deficit_thin_core
end StrongCliqueWeighted
