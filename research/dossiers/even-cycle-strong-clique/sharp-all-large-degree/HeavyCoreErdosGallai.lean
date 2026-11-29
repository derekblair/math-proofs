import PathDensityTheorem

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Erdős–Gallai complement-edge bound on the large heavy core. -/
theorem heavy_core_half_complement_bound [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (I Z : Finset V) (k : ℕ) (hk : 3 ≤ k) (hq : k < I.card)
    (hI : I.card ≤ 2*k-1) (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    2*I.card.choose 2 ≤ 2*(insideEdges G.edgeFinset I).card + I.card*(2*k-1-I.card) := by
  classical
  let d := 2*k-1-I.card
  have hcount := inside_compl_add_inside G I
  have hup : 2*(insideEdges Gᶜ.edgeFinset I).card ≤ I.card*d := by
    apply PathDensity.erdos_gallai_path_in_finset
    intro p hp
    obtain ⟨hn,hchain,hmem⟩ := hp
    let l := p.attach.map
      (fun a ↦ (⟨a.val, hmem a.val a.property⟩ : {x : V // x ∈ I}))
    have hmap : l.map Subtype.val = p := by
      change List.map Subtype.val (List.map _ p.attach) = p
      rw [List.map_map]
      change p.attach.map (fun i ↦ id i.val) = p
      rw [List.attach_map_val, List.map_id]
    have hnd : l.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hn)
    have hmissing : l.IsChain (fun a b ↦ ¬ G.Adj a.val b.val) := by
      rw [← List.isChain_map (R := fun a b ↦ ¬ G.Adj a b) Subtype.val, hmap]
      exact hchain.imp (fun a b h ↦ (SimpleGraph.compl_adj G a b).mp h |>.2)
    have hl : l.length = p.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    have hab := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k hk hq hI
      hIZ hheavy hno l hnd hmissing
    dsimp [d]
    omega
  dsimp [d] at hup
  omega

#print axioms heavy_core_half_complement_bound
end StrongCliqueWeighted
