import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Checker

/-!
# Local rules for searches rooted at a short cycle

Here no label has a global degree cap. Independence of the vertices of
degree at least four supplies a cap of three at any of their neighbours.
The parameter `g` excludes shorter cycles. In the triangle case `g = 3`
we also assume that all vertices on triangles have degree three. We
discharge triangles containing a higher degree separately, with `g = 0`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Girth

open SimpleGraph Completion

structure Model {n : ℕ} (g : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop where
  lower : ∀ u v, G.Adj u v → 3 ≤ G.degree u
  independent : ∀ u v, G.Adj u v → 4 ≤ G.degree v → G.degree u ≤ 3
  avoids : ¬HasDyadicCycle G
  shorter : ∀ k, 3 ≤ k → k < g → ¬HasCycleOfLength G k
  triangle : g = 3 → ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → G.degree u ≤ 3

def Refuted (n g : ℕ) (st : State) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Model g G →
    Inv G st.1 st.2.1 st.2.2 → SymmetricMask n st.2.1 → False

variable {n g P A S : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem Model.of_iso [DecidableRel H.Adj] (hG : Model g G) (e : H ≃g G) : Model g H where
  lower u v h := by rw [← e.degree_eq]; exact hG.lower _ _ (e.map_rel_iff.mpr h)
  independent u v h hv := by
    rw [← e.degree_eq] at hv ⊢
    exact hG.independent _ _ (e.map_rel_iff.mpr h) hv
  avoids h := hG.avoids ((hasDyadicCycle_iff_of_iso e).mp h)
  shorter k hk hl h := hG.shorter k hk hl ((hasCycleOfLength_iff_of_iso e).mp h)
  triangle hg u v w huv huw hvw := by
    rw [← e.degree_eq]
    exact hG.triangle hg _ _ _ (e.map_rel_iff.mpr huv)
      (e.map_rel_iff.mpr huw) (e.map_rel_iff.mpr hvw)

theorem orbit_spec (hG : Model g G) (hI : Inv G P A S) (hA : SymmetricMask n A)
    {u v : Fin n} (hy : Refuted n g (addPair n P u v,A,S))
    {m : Moves} (h : orbitOK n 3 P A S u v m = true) :
    ∀ w ∈ targets m, ∃ hw : w < n, ¬G.Adj u ⟨w,hw⟩ := by
  induction m with
  | nil => exact fun _ h => nomatch h
  | cons p m ih =>
    change ((Nat.blt p.1 n && Nat.beq (relabel p.2 u) u && Nat.beq (relabel p.2 v) p.1 &&
      preserves n 3 P A S p.2) && orbitOK n 3 P A S u v m) = true at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hw,hu⟩,hv⟩,hp⟩,hm⟩ := h
    refine List.forall_mem_cons.mpr ⟨⟨hw,fun he => ?_⟩, ih hm⟩
    obtain ⟨e,_,hJ⟩ := permuted_state (u := u) (v := v) hI hA hp hu hv he
    exact hy _ (hG.of_iso (comapIso G e)) hJ hA

noncomputable def neighbours (n P u k : ℕ) (l : List ℕ) : Bool :=
  allLt n l && nodupB l && allNbr n P u l && Nat.beq (lenB l) k

noncomputable def onTriangle (n g P u v w : ℕ) : Bool :=
  Nat.beq g 3 && Nat.blt v n && Nat.blt w n && pb n P u v && pb n P u w && pb n P v w

theorem degree_ge (hI : Inv G P A S) {u : Fin n} {l : List ℕ} {k : ℕ}
    (h : neighbours n P u k l = true) : k ≤ G.degree u := by
  simp only [neighbours, Bool.and_eq_true, allLt_iff, nodupB_iff, allNbr_iff,
    Nat.beq_eq, lenB_eq] at h
  obtain ⟨⟨⟨hlt,hnd⟩,hnb⟩,rfl⟩ := h
  rw [← card_finsetOf_eq n hlt hnd, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact (G.mem_neighborFinset _ _).mpr (hI.pos _ _ (hnb x hx))

theorem degree_le (hG : Model g G) (hI : Inv G P A S) {u : Fin n} {v w : ℕ}
    (h : onTriangle n g P u v w = true) : G.degree u ≤ 3 := by
  simp only [onTriangle, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hg,hv⟩,hw⟩,huv⟩,huw⟩,hvw⟩ := h
  exact hG.triangle hg u ⟨v,hv⟩ ⟨w,hw⟩
    (hI.pos _ _ huv) (hI.pos _ _ huw) (hI.pos _ _ hvw)

theorem close_three (hI : Inv G P A S) {u : Fin n} {l : List ℕ}
    (h : neighbours n P u 3 l = true) (hd : G.degree u ≤ 3) :
    Inv G P A (Nat.lor S (Nat.shiftLeft 1 u)) := by
  simp only [neighbours, Bool.and_eq_true, allLt_iff, nodupB_iff, allNbr_iff,
    Nat.beq_eq, lenB_eq] at h
  obtain ⟨⟨⟨hlt,hnd⟩,hnb⟩,hlen⟩ := h
  exact close_of_degree_le hI hlt hnd hnb (by omega)

/-- An optional list of (prefix length, block) pairs for the girth bound. -/
abbrev Blocks := List (ℕ × ℕ)

noncomputable def extra (n g P u : ℕ) (bs : Blocks) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ r =>
    cond (Nat.blt 0 p.1 && Nat.blt (Nat.add p.1 2) g)
      (Nat.lor (packed n P u p.1 p.2) r) r) bs

theorem extra_excludes (hG : Model g G) (hI : Inv G P A S) {u v : Fin n} {bs : Blocks}
    (h : tb (extra n g P u bs) v = true) : ¬G.Adj u v := by
  intro he
  induction bs with
  | nil => exact absurd h (by change tb 0 v ≠ true; simp [tb_zero])
  | cons p bs ih =>
    change tb (cond (Nat.blt 0 p.1 && Nat.blt (Nat.add p.1 2) g)
      (Nat.lor (packed n P u p.1 p.2) (extra n g P u bs)) (extra n g P u bs)) v = true at h
    cases hb : (Nat.blt 0 p.1 && Nat.blt (Nat.add p.1 2) g) with
    | false => rw [hb, Bool.cond_false] at h; exact ih h
    | true =>
      rw [hb, Bool.cond_true, tb_lor, Bool.or_eq_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hb
      rcases h with hp | hr
      · exact hG.shorter (p.1 + 2) (by omega) hb.2
          (packed_cycle (k := p.1) hI hb.1 hp he)
      · exact ih hr

noncomputable def finish (n g P A S u x y a b c : ℕ) (bs : Blocks) : Bool :=
  (Nat.blt u n && Nat.blt x n && pb n P u x) &&
    Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n)
      (Nat.lor (listMask [x,y]) (Nat.lor (packed n P u 2 a)
        (Nat.lor (packed n P u 6 b) (Nat.lor (packed n P u 14 c) (extra n g P u bs))))))) 0

theorem finish_sound (hG : Model g G) (hI : Inv G P A S)
    {u x y a b c : ℕ} {bs : Blocks} (h : finish n g P A S u x y a b c bs = true) : False := by
  simp only [finish, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hu,hx⟩,hw⟩,hz⟩ := h
  let w : Fin n := ⟨u,hu⟩
  have hsub : G.neighborFinset w ⊆ finsetOf n [x,y] := by
    intro v hv
    have he := (G.mem_neighborFinset _ _).mp hv
    have hp := poss_sound hI he
    have h0 := congrArg (fun m => tb m v) hz
    simp only [tb_zero, tb_land, tb_xor, tb_fullM, tb_lor, decide_eq_true v.isLt,
      show tb (poss n P A S u) v = true from hp] at h0
    have h1 : tb (listMask [x,y]) v = true ∨ tb (packed n P u 2 a) v = true ∨
        tb (packed n P u 6 b) v = true ∨ tb (packed n P u 14 c) v = true ∨
        tb (extra n g P u bs) v = true := by
      simpa only [Bool.true_and, Bool.true_bne, Bool.not_eq_false', Bool.or_eq_true] using h0
    simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with h' | h' | h' | h' | h'
    · exact (tb_listMask _ _).mp h'
    · exact False.elim (hG.avoids ⟨2,packed_cycle (u := w) (k := 2) hI (by decide) h' he⟩)
    · exact False.elim (hG.avoids ⟨3,packed_cycle (u := w) (k := 6) hI (by decide) h' he⟩)
    · exact False.elim (hG.avoids ⟨4,packed_cycle (u := w) (k := 14) hI (by decide) h' he⟩)
    · exact absurd he (extra_excludes (u := w) (v := v) hG hI h')
  have hcard := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hcard
  exact Nat.not_lt_of_le ((hG.lower w ⟨x,hx⟩ (hI.pos _ _ hw)).trans
    (hcard.trans (card_finsetOf_le n [x,y]))) (by simp)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Girth
