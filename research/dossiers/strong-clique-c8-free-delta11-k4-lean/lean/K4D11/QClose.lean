module

public import K4D11.QTrans
public import K4D12.Cell43

/-!
  `K4D11.QClose`: the closing steps of Lemma Q (`PROOF_K4D11.md` §9). `Q` is a 5-set carrying
  `≥ 8` edges of the strong clique `C`; `A v = Q ∩ N(v)`. An outside path `O` plus a `Q`-path of
  `8 − |O|` vertices closes a `C₈` (`close3`, `close4`, `close5`), and an outside `C`-edge `vw` has
  `|A v ∪ A w| ≥ 3` (`cover3`). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A v = Q ∩ N(v)`. -/
abbrev AQ (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (v : V) : Finset V :=
  Q.filter (G.Adj v)

/-- The `C`-edges inside `Q`. -/
abbrev CinQ (C : Finset (Sym2 V)) (Q : Finset V) : ℕ := (C.filter fun e => ∀ v ∈ e, v ∈ Q).card

/-- A `Q`-path of `3` or `4` vertices between two distinct vertices of `Q`. -/
theorem qpathV {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V} (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q)
    {p p' : V} (hp : p ∈ Q) (hp' : p' ∈ Q) (hne : p ≠ p') (k : ℕ) (hk : k = 3 ∨ k = 4) :
    ∃ P : List V, P.length = k ∧ P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some p ∧
      P.getLast? = some p' ∧ ∀ x ∈ P, x ∈ Q := by
  have hn : Fintype.card (Q : Set V) = 5 := (card_coe_finset Q).trans hQ
  have hE : 8 ≤ (G.induce (Q : Set V)).edgeFinset.card :=
    le_trans hCQ (card_Cin_le_induce G C (fun a b h => hC.1 _ h) Q)
  obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := qpath (G.induce (Q : Set V)) hn hE
    (a := ⟨p, hp⟩) (b := ⟨p', hp'⟩) (fun h => hne (congrArg Subtype.val h)) k hk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := path_of_induce hlen hnd hch hhd hlast
  exact ⟨_, h1, h2, h3, h4, h5, h6⟩

/-- A Hamilton path of `Q` from `p` ending at `p1` or `p2`. -/
theorem qhamV {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V} (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q)
    {p p1 p2 : V} (hp : p ∈ Q) (hp1 : p1 ∈ Q) (hp2 : p2 ∈ Q) (h1 : p ≠ p1) (h2 : p ≠ p2)
    (h12 : p1 ≠ p2) :
    ∃ b, (b = p1 ∨ b = p2) ∧ ∃ P : List V, P.length = 5 ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      P.head? = some p ∧ P.getLast? = some b ∧ ∀ x ∈ P, x ∈ Q := by
  have hn : Fintype.card (Q : Set V) = 5 := (card_coe_finset Q).trans hQ
  have hE : 8 ≤ (G.induce (Q : Set V)).edgeFinset.card :=
    le_trans hCQ (card_Cin_le_induce G C (fun a b h => hC.1 _ h) Q)
  obtain ⟨b, hb, P, hlen, hnd, hch, hhd, hlast⟩ := qham (G.induce (Q : Set V)) hn hE
    (a := ⟨p, hp⟩) (b1 := ⟨p1, hp1⟩) (b2 := ⟨p2, hp2⟩)
    (fun h => h1 (congrArg Subtype.val h)) (fun h => h2 (congrArg Subtype.val h))
    (fun h => h12 (congrArg Subtype.val h))
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := path_of_induce hlen hnd hch hhd hlast
  refine ⟨b.1, ?_, _, g1, g2, g3, g4, g5, g6⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `(Q-cover)`: an outside `C`-edge `vw` sees at least three vertices of `Q`. -/
theorem cover3 {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V} (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q)
    {v w : V} (hvw : s(v, w) ∈ C) (hv : v ∉ Q) (hw : w ∉ Q) :
    3 ≤ (AQ G Q v ∪ AQ G Q w).card := by
  by_contra hlt
  push Not at hlt
  have hS : 2 < (Q \ (AQ G Q v ∪ AQ G Q w)).card :=
    lt_of_lt_of_le (by omega) (Finset.le_card_sdiff _ _)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hS
  have hout : ∀ {u}, u ∈ Q \ (AQ G Q v ∪ AQ G Q w) → u ∈ Q ∧ ¬ G.Adj v u ∧ ¬ G.Adj w u := by
    intro u hu
    obtain ⟨huQ, hu'⟩ := Finset.mem_sdiff.mp hu
    refine ⟨huQ, fun h => hu' (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huQ, h⟩)),
      fun h => hu' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huQ, h⟩))⟩
  obtain ⟨haQ, hva, hwa⟩ := hout ha
  obtain ⟨hbQ, hvb, hwb⟩ := hout hb
  obtain ⟨hcQ, hvc, hwc⟩ := hout hc
  have hnoC : ∀ {q1 q2 : V}, q1 ∈ Q → q2 ∈ Q → ¬ G.Adj v q1 → ¬ G.Adj w q1 → ¬ G.Adj v q2 →
      ¬ G.Adj w q2 → s(q1, q2) ∉ C := fun hs ht h1 h2 h3 h4 hst => by
    rcases cover_of_strong hC hvw hv hw hst hs ht with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  have hn : Fintype.card (Q : Set V) = 5 := (card_coe_finset Q).trans hQ
  have hE : 8 ≤ ((cG G C hC).induce (Q : Set V)).edgeFinset.card :=
    le_trans hCQ (card_Cin_le_induce (cG G C hC) C (fun a b h => h) Q)
  exact indep3 ((cG G C hC).induce (Q : Set V)) hn hE (a := ⟨a, haQ⟩) (b := ⟨b, hbQ⟩)
    (c := ⟨c, hcQ⟩) (fun h => hab (congrArg Subtype.val h)) (fun h => hac (congrArg Subtype.val h))
    (fun h => hbc (congrArg Subtype.val h)) (hnoC haQ hbQ hva hwa hvb hwb)
    (hnoC haQ hcQ hva hwa hvc hwc) (hnoC hbQ hcQ hvb hwb hvc hwc)

/-- Glue an outside path `O` and a `Q`-path `P` with `|O| + |P| = 8` into a `C₈`. -/
theorem close_gen {G : SimpleGraph V} (hC8 : IsC2kFree G 4) {Q : Finset V} {P O : List V}
    {p p' : V} (hlen : P.length + O.length = 8) (hhd : P.head? = some p)
    (hlast : P.getLast? = some p') (hnd : P.Nodup) (hch : P.IsChain G.Adj) (hPQ : ∀ x ∈ P, x ∈ Q)
    (hO : O ≠ []) (hOnd : O.Nodup) (hOch : O.IsChain G.Adj) (hOQ : ∀ o ∈ O, o ∉ Q)
    (h1 : G.Adj p' (O.head hO)) (h2 : G.Adj (O.getLast hO) p) : False := by
  obtain ⟨u, c, hc, hclen⟩ := KGen.CCKP43M.glue_path_cycle (G := G) P O (by omega) hhd hlast hnd
    hch hO hOnd hOch (fun q hq hqP => hOQ q hq (hPQ q hqP)) h1 h2
  exact hC8 ⟨u, c, hc, by omega⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}

/-- `close5`: outside path `o₁…o₅`, `p ∈ A o₅`, `p' ∈ A o₁`, `p ≠ p'`. -/
theorem close5 (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V}
    (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q) {o1 o2 o3 o4 o5 p p' : V}
    (hnd : [o1, o2, o3, o4, o5].Nodup) (h12 : G.Adj o1 o2) (h23 : G.Adj o2 o3)
    (h34 : G.Adj o3 o4) (h45 : G.Adj o4 o5) (hO : ∀ o ∈ [o1, o2, o3, o4, o5], o ∉ Q)
    (hp : p ∈ AQ G Q o5) (hp' : p' ∈ AQ G Q o1) (hne : p ≠ p') : False := by
  obtain ⟨hpQ, hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp'Q, hp'⟩ := Finset.mem_filter.mp hp'
  obtain ⟨P, hlen, hPnd, hch, hhd, hlast, hPQ⟩ := qpathV hC hQ hCQ hpQ hp'Q hne 3 (Or.inl rfl)
  exact close_gen hC8 (O := [o1, o2, o3, o4, o5]) (by simp [hlen]) hhd hlast hPnd hch hPQ
    (List.cons_ne_nil _ _) hnd (by simp [List.isChain_cons_cons, h12, h23, h34, h45]) hO hp'.symm hp

/-- `close4`: outside path `o₁…o₄`, `p ∈ A o₄`, `p' ∈ A o₁`, `p ≠ p'`. -/
theorem close4 (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V}
    (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q) {o1 o2 o3 o4 p p' : V}
    (hnd : [o1, o2, o3, o4].Nodup) (h12 : G.Adj o1 o2) (h23 : G.Adj o2 o3)
    (h34 : G.Adj o3 o4) (hO : ∀ o ∈ [o1, o2, o3, o4], o ∉ Q)
    (hp : p ∈ AQ G Q o4) (hp' : p' ∈ AQ G Q o1) (hne : p ≠ p') : False := by
  obtain ⟨hpQ, hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp'Q, hp'⟩ := Finset.mem_filter.mp hp'
  obtain ⟨P, hlen, hPnd, hch, hhd, hlast, hPQ⟩ := qpathV hC hQ hCQ hpQ hp'Q hne 4 (Or.inr rfl)
  exact close_gen hC8 (O := [o1, o2, o3, o4]) (by simp [hlen]) hhd hlast hPnd hch hPQ
    (List.cons_ne_nil _ _) hnd (by simp [List.isChain_cons_cons, h12, h23, h34]) hO hp'.symm hp

/-- `close3`: outside path `o₁o₂o₃` with `|A o₁| ≥ 3` and `A o₃ ≠ ∅`. -/
theorem close3 (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V}
    (hQ : Q.card = 5) (hCQ : 8 ≤ CinQ C Q) {o1 o2 o3 p : V}
    (hnd : [o1, o2, o3].Nodup) (h12 : G.Adj o1 o2) (h23 : G.Adj o2 o3)
    (hO : ∀ o ∈ [o1, o2, o3], o ∉ Q) (hp : p ∈ AQ G Q o3) (h1 : 3 ≤ (AQ G Q o1).card) : False := by
  obtain ⟨hpQ, hpa⟩ := Finset.mem_filter.mp hp
  have h2 : 1 < ((AQ G Q o1).erase p).card := by
    have := Finset.pred_card_le_card_erase (s := AQ G Q o1) (a := p); omega
  obtain ⟨p1, hp1, p2, hp2, h12'⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hp1p, hp1⟩ := Finset.mem_erase.mp hp1
  obtain ⟨hp2p, hp2⟩ := Finset.mem_erase.mp hp2
  obtain ⟨hp1Q, hp1a⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hp2Q, hp2a⟩ := Finset.mem_filter.mp hp2
  obtain ⟨b, hb, P, hlen, hPnd, hch, hhd, hlast, hPQ⟩ :=
    qhamV hC hQ hCQ hpQ hp1Q hp2Q (Ne.symm hp1p) (Ne.symm hp2p) h12'
  have hbA : G.Adj o1 b := by rcases hb with rfl | rfl <;> assumption
  exact close_gen hC8 (O := [o1, o2, o3]) (by simp [hlen]) hhd hlast hPnd hch hPQ
    (List.cons_ne_nil _ _) hnd (by simp [List.isChain_cons_cons, h12, h23]) hO hbA.symm hpa

end
end K4D11
