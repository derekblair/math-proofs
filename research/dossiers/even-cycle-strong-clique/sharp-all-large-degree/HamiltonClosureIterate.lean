import HamiltonClosure

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V]

/-- Close every missing edge of a target relation, without enlarging it
elsewhere. Only pairs on S are considered. This permits a degree-two
dummy whose nonedges stay untouched throughout induction. -/
theorem closechain_subrelation_of_degree (A B : V → V → Prop)
    (hsA : ∀ a b, A a b → A b a) (hlA : ∀ a, ¬A a a)
    (hsB : ∀ a b, B a b → B b a) (hlB : ∀ a, ¬B a a)
    (hle : ∀ a b, A a b → B a b)
    (S : Finset V) (hS : 3 ≤ S.card)
    [inst : DecidableRel A]
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, B x y → ¬A x y →
      S.card ≤ (S.filter (A x)).card+(S.filter (A y)).card)
    (l : List V) (hn : l.Nodup) (hlen : l.length = S.card)
    (hmem : ∀ x ∈ l, x ∈ S) (hc : CloseChain B l) :
    ∃ c : List V, c.Perm l ∧ CloseChain A c := by
  classical
  let missing := fun R : V → V → Prop ↦ (S ×ˢ S).filter (fun e ↦ B e.1 e.2 ∧ ¬R e.1 e.2)
  have aux : ∀ n (R : V → V → Prop), (missing R).card = n →
      (∀ a b, R a b → R b a) → (∀ a, ¬R a a) →
      (∀ a b, R a b → B a b) →
      (∀ x ∈ S, ∀ y ∈ S, B x y → ¬R x y →
        S.card ≤ (S.filter (fun a ↦ R x a)).card+(S.filter (fun a ↦ R y a)).card) →
      ∃ c : List V, c.Perm l ∧ CloseChain R c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hN hsR hlR hRB hD
      by_cases hE : ∃ x ∈ S, ∃ y ∈ S, B x y ∧ ¬R x y
      · obtain ⟨x,hx,y,hy,hxy,hRxy⟩ := hE
        let T := AddLink R x y
        have hxB : (x,y) ∈ missing R := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy,hRxy⟩
        have hsT : ∀ a b, T a b → T b a := by
          intro a b h
          rcases h with hr | h₁ | h₂
          · exact Or.inl (hsR _ _ hr)
          · exact Or.inr (Or.inr ⟨h₁.2,h₁.1⟩)
          · exact Or.inr (Or.inl ⟨h₂.2,h₂.1⟩)
        have hTB : ∀ a b, T a b → B a b := by
          intro a b h
          rcases h with hr | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hRB _ _ hr
          · exact hxy
          · exact hsB _ _ hxy
        have hSub : missing T ⊆ (missing R).erase (x,y) := by
          intro e he
          obtain ⟨heP,heB,heT⟩ := Finset.mem_filter.mp he
          refine Finset.mem_erase.mpr ⟨?_,?_⟩
          · rintro rfl
            exact heT (Or.inr (Or.inl ⟨rfl,rfl⟩))
          · exact Finset.mem_filter.mpr ⟨heP,heB,fun hr ↦ heT (Or.inl hr)⟩
        have hLT : (missing T).card < n := by
          have he := Finset.card_erase_of_mem hxB
          have hp := Finset.card_pos.mpr ⟨_,hxB⟩
          have hq := Finset.card_le_card hSub
          omega
        have hiDeg (v : V) : (S.filter (fun a ↦ R v a)).card ≤
            (S.filter (fun a ↦ T v a)).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨hS',hr⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hS',Or.inl hr⟩
        obtain ⟨c,hcP,hcT⟩ := ih (missing T).card hLT T rfl hsT
          (fun a h ↦ hlB a (hTB a a h)) hTB (by
            intro u hu v hv hb hnR
            exact (hD u hu v hv hb (fun hr ↦ hnR (Or.inl hr))).trans
              (Nat.add_le_add (hiDeg u) (hiDeg v)))
        have hLP : c.length = S.card := hcP.length_eq.trans hlen
        obtain ⟨c',hc'P,hc'R⟩ := closechain_addlink_remove R hsR hlR S x y hS
          (hD x hx y hy hxy hRxy) c (hcP.nodup_iff.mpr hn) hLP
          (fun z hz ↦ hmem z (hcP.mem_iff.mp hz)) hcT
        exact ⟨c',hc'P.trans hcP,hc'R⟩
      · have hbr : ∀ a ∈ S, ∀ b ∈ S, B a b → R a b := by
          intro a ha b hb hab
          by_contra hnR
          exact hE ⟨a,ha,b,hb,hab,hnR⟩
        refine ⟨l,List.Perm.refl l,chain_imp_mem B R l hc.1
          (fun a ha b hb ↦ hbr a (hmem a ha) b (hmem b hb)),?_⟩
        intro a ha b hb
        exact hbr a (hmem a (List.mem_of_mem_getLast? ha))
          b (hmem b (List.mem_of_mem_head? hb)) (hc.2 a ha b hb)
  apply aux (missing A).card A rfl hsA hlA hle
  intro x hx y hy hB hnA
  have hEq (v : V) :
      @Finset.filter V (fun a ↦ A v a) (fun a ↦ Classical.propDecidable (A v a)) S =
        @Finset.filter V (A v) (inst v) S := by
    ext a
    simp only [Finset.mem_filter]
  rw [hEq x,hEq y]
  exact hdeg x hx y hy hB hnA

#print axioms closechain_subrelation_of_degree
end StrongCliqueWeighted.PathDensity
