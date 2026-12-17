import FourEqualityCycle

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

theorem cycleWeight_map (w : W → W → ℕ) {V : Type*} (f : V → W) (l : List V) :
    cycleWeight w (l.map f) = cycleWeight (fun a b ↦ w (f a) (f b)) l := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons,cycleWeight]
    rw [← pathWeight_map w f]
    simp

/-- If the core consists of four pairwise nonadjacent roots, all four
steps of a cyclic order are doubled. -/
theorem four_root_core_nonempty_edge (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (I Z : Finset W) (hCard : I.card = 4)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 6 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    1 ≤ (insideEdges G.edgeFinset I).card := by
  classical
  by_contra h
  have he : insideEdges G.edgeFinset I = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have ha (a b : {x : W // x ∈ I}) : ¬ G.Adj a.val b.val := by
    intro hab
    have hm : s(a.val,b.val) ∈ insideEdges G.edgeFinset I := by
      apply mem_insideEdges.mpr
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hab,?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      · exact a.property
      · exact b.property
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  apply ambient_cycle_of_heavy_core_weight G H hHG hS I Z 4 (by decide) hIZ hheavy hno
  let f : Fin 4 ≃ {x : W // x ∈ I} := (Fintype.equivFinOfCardEq (by simpa using hCard)).symm
  let l := ([0,1,2,3] : List (Fin 4)).map f
  refine ⟨l,(show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map f.injective,by simp [l],?_⟩
  intro D
  simp [l,cycleWeight,pathWeight_cons₂,ha]

theorem heavy_three_strict_density (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (I Z : Finset W) (k : ℕ) (hk : 5 ≤ k) (hCard : I.card+4 = 2*k)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    2*I.card.choose 2 ≤ 2*(insideEdges G.edgeFinset I).card + (I.card*3-2) := by
  classical
  have hk3 : 3 ≤ k := by omega
  have hp (l : List W) (hl : PathDensity.InSetPath Gᶜ.Adj I l) : l.length ≤ 4 := by
    let p := l.attach.map
      (fun a ↦ (⟨a.val,hl.2.2 a.val a.property⟩ : {x : W // x ∈ I}))
    have hmap : p.map Subtype.val = l := by
      change List.map Subtype.val (List.map _ l.attach) = l
      rw [List.map_map]
      change l.attach.map (fun i ↦ id i.val) = l
      rw [List.attach_map_val,List.map_id]
    have hnd : p.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hl.1)
    have hc : p.IsChain (fun a b ↦ ¬ G.Adj a.val b.val) := by
      rw [← List.isChain_map (R := fun a b ↦ ¬ G.Adj a b) Subtype.val,hmap]
      exact hl.2.1.imp (fun a b h ↦ ((SimpleGraph.compl_adj G a b).mp h).2)
    have hL : p.length = l.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    have hb := no_long_missing_path_on_heavy_core G H hHG hS I Z k hk3
      (by omega) (by omega) hIZ hheavy hno p hnd hc
    omega
  have hb := PathDensity.erdos_gallai_path_in_finset Gᶜ I 3 hp
  have hstrict : 2*(insideEdges Gᶜ.edgeFinset I).card < I.card*3 := by
    by_contra hh
    have heq : 2*(insideEdges Gᶜ.edgeFinset I).card = I.card*3 := by omega
    obtain ⟨L,hLN,hmem,hLength,hw⟩ := four_equality_cycle Gᶜ I (by omega) hp heq
    let p := L.attach.map
      (fun a ↦ (⟨a.val,hmem a.val a.property⟩ : {x : W // x ∈ I}))
    have hmap : p.map Subtype.val = L := by
      change List.map Subtype.val (List.map _ L.attach) = L
      rw [List.map_map]
      change L.attach.map (fun i ↦ id i.val) = L
      rw [List.attach_map_val,List.map_id]
    have hnd : p.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hLN)
    have hL : p.length = L.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    apply ambient_cycle_of_heavy_core_weight G H hHG hS I Z k hk3 hIZ hheavy hno
    refine ⟨p,hnd,by omega,?_⟩
    intro D
    rw [← cycleWeight_map (fun a b ↦ @ite ℕ (G.Adj a b) (D a b) 1 2) Subtype.val p,hmap]
    have hw₀ := hw (inferInstance : DecidableRel (Gᶜᶜ).Adj)
    have hx : (fun a b ↦ @ite ℕ (G.Adj a b) (D a b) 1 2) =
        (fun a b ↦ if Gᶜᶜ.Adj a b then 1 else 2) := by
      funext a b
      by_cases h : G.Adj a b
      · rw [if_pos h,if_pos (by simpa using h : Gᶜᶜ.Adj a b)]
      · rw [if_neg h,if_neg (by simpa using h : ¬ Gᶜᶜ.Adj a b)]
    rw [hx,hw₀]
    omega
  have ht := inside_compl_add_inside G I
  omega

#print axioms four_root_core_nonempty_edge
#print axioms heavy_three_strict_density
end StrongCliqueWeighted
