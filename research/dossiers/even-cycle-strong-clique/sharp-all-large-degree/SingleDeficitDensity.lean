import PathDegeneracy

namespace StrongCliqueWeighted

open scoped BigOperators
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Restricted handshaking bound that counts each edge in the induced
set twice, with no edges incident to outside vertices. -/
theorem twice_inside_card_le_of_uniform_degree (B : SimpleGraph W)
    [DecidableRel B.Adj] (I : Finset W) (d : ℕ)
    (hd : ∀ a ∈ I, (I.filter (B.Adj a)).card ≤ d) :
    2*(insideEdges B.edgeFinset I).card ≤ I.card*d := by
  classical
  let E := insideEdges B.edgeFinset I
  have hit : hitEdges E I = E := by
    ext e
    rw [mem_hitEdges]
    constructor
    · exact And.left
    · intro he
      refine ⟨he,?_⟩
      induction e using Sym2.ind with
      | h a b => exact ⟨a,(mem_insideEdges.mp he).2 a (by simp),by simp⟩
  have int : insideEdges E I = E := by
    ext e
    rw [mem_insideEdges]
    exact ⟨And.left, fun he ↦ ⟨he,(mem_insideEdges.mp he).2⟩⟩
  have hinc : ∀ a ∈ I, (incEdges E a).card ≤ d := by
    intro a ha
    have hs : incEdges E a ⊆ (I.filter (B.Adj a)).image (fun b ↦ s(a,b)) := by
      intro e he
      obtain ⟨hE,ham⟩ := mem_incEdges.mp he
      obtain ⟨hB,hI⟩ := mem_insideEdges.mp hE
      induction e using Sym2.ind with
      | h x y =>
        rcases Sym2.mem_iff.mp ham with rfl | rfl
        · exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
            ⟨hI y (by simp),SimpleGraph.mem_edgeFinset.mp hB⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
            ⟨hI x (by simp),(SimpleGraph.mem_edgeFinset.mp hB).symm⟩,Sym2.eq_swap⟩
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (hd a ha))
  have hsum := sum_incidence_cut E I
    (fun e he ↦ ambient_no_diagonal B e (mem_insideEdges.mp he).1)
  rw [hit,int] at hsum
  have hB : (∑ a ∈ I, (incEdges E a).card) ≤ I.card*d := by
    simpa using (Finset.sum_le_sum (fun a ha ↦ hinc a ha) :
      (∑ a ∈ I, (incEdges E a).card) ≤ ∑ _ ∈ I, d)
  change 2*E.card ≤ _
  omega

/-- When only one heavy root is missing, any two missing adjacencies
at the same vertex give a forbidden three-vertex missing-edge path. -/
theorem heavy_core_single_deficit_density
    (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (I Z : Finset W) (k : ℕ) (hk : 3 ≤ k)
    (hI : I.card + 1 = 2*k-1) (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    2*(I.card.choose 2) ≤ 2*(insideEdges G.edgeFinset I).card + I.card := by
  classical
  have hcount := inside_compl_add_inside G I
  have hd : ∀ a ∈ I, (I.filter (Gᶜ.Adj a)).card ≤ 1 := by
    intro a ha
    apply Finset.card_le_one.mpr
    intro b hb c hc
    obtain ⟨hbI,hab⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcI,hac⟩ := Finset.mem_filter.mp hc
    by_contra hbc
    have hn₁ : a ≠ b := hab.ne
    have hn₂ : a ≠ c := hac.ne
    let p : List {x : W // x ∈ I} := [⟨b,hbI⟩,⟨a,ha⟩,⟨c,hcI⟩]
    have hn : p.Nodup := by
      simp [p,hn₁,hn₂,hbc,Ne.symm hn₁]
    have hchain : p.IsChain (fun a b ↦ ¬G.Adj a.val b.val) := by
      have h₁ := (SimpleGraph.compl_adj G b a).mp hab.symm
      have h₂ := (SimpleGraph.compl_adj G a c).mp hac
      simp [p,List.isChain_cons_cons,h₁.2,h₂.2]
    have hbad := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k hk
      (by omega) (by omega) hIZ hheavy hno p hn hchain
    simp [p] at hbad
    omega
  have h := twice_inside_card_le_of_uniform_degree Gᶜ I 1 hd
  omega

#print axioms heavy_core_single_deficit_density
end StrongCliqueWeighted
