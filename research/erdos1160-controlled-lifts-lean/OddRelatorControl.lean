import OddHallSection
import OddSylowPlacement

namespace OddRelatorControl

/-- Place the chosen lower generators and the additional cyclic generator in a
single Sylow subgroup, then choose simultaneous lifts in the original group. -/
theorem controlled_lifts
    {G Γ Q A B : Type*} [Group G] [Group Γ] [Group Q] [Finite Q]
    {p : ℕ} [pp : Fact p.Prime]
    (π : G →* Γ) (hπ : Function.Surjective π)
    (q : Γ →* Q) (hq : Function.Surjective q)
    (hcop : ¬ p ∣ Nat.card q.ker)
    (T W : Subgroup Q) [W.Normal] (hTW : T ≤ W)
    (hT : IsPGroup p T) (hindex : ¬ p ∣ T.relIndex W)
    (u : ℕ) (hcard : Nat.card (Q ⧸ W) = p^u) [IsCyclic (Q ⧸ W)]
    (lower : A → T) (outside : B → Q) :
    ∃ (S : Sylow p Q) (g : Q) (hTS : T ≤ (S : Subgroup Q))
      (hgS : g ∈ (S : Subgroup Q))
      (lift : (A ⊕ Unit) ⊕ B → G),
      (S : Subgroup Q) ⊓ W = T ∧
      (∀ x : Q ⧸ W, x ∈ Subgroup.zpowers (QuotientGroup.mk' W g)) ∧
      g^(p^u) ∈ T ∧
      (∀ t ∈ T, g * t * g⁻¹ ∈ T) ∧
      let gen : A ⊕ Unit → (S : Subgroup Q) :=
        Sum.elim (fun a => ⟨(lower a : Q), hTS (lower a).property⟩) (fun _ => ⟨g,hgS⟩)
      (∀ i, q (π (lift i)) = Sum.elim (fun a => (gen a : Q)) outside i) ∧
      (∀ w : FreeGroup (A ⊕ Unit), FreeGroup.lift gen w = 1 →
        FreeGroup.lift lift (FreeGroup.map Sum.inl w) ∈ π.ker) := by
  obtain ⟨S,g,hTS,hMeet,_,hgS,hgen,hpow,hconj⟩ :=
    OddSylowPlacement.choose_cyclic_lift T W hTW hT hindex u hcard
  obtain ⟨n,hn⟩ := S.isPGroup'.exists_card_eq
  have hc : (Nat.card q.ker).Coprime (Nat.card (S : Subgroup Q)) := by
    rw [hn]
    exact pp.out.coprime_pow_of_not_dvd hcop
  let gen : A ⊕ Unit → (S : Subgroup Q) :=
    Sum.elim (fun a => ⟨(lower a : Q), hTS (lower a).property⟩) (fun _ => ⟨g,hgS⟩)
  obtain ⟨lift, hl, hw⟩ :=
    OddHallSection.lift_mixed_generators π hπ q hq (S : Subgroup Q) hc gen outside
  exact ⟨S,g,hTS,hgS,lift,hMeet,hgen,hpow,hconj,hl,hw⟩

end OddRelatorControl
