module

public import K4D9Z.Norm
public import K4D9Z.Roots
public import K4D10G.Cell43.Setup
public import K4D10M.SL
public import K4D10M.Bridge
public import K4D10W.Gen
public import K4D10F.Cell51

/-!
K4D9B.Emb9 — B3 item 6(a) stage 1 (DESIGN_REST_NEON §5.3; native, Neon review pending). For a C₈-free `G`, a strong clique
`C` that is 7-sparse (every 7 vertices span ≤ 17 C-edges) and a 9-set `Q` spanning ≥ 19 C-edges, the normalised labelling
`e` of `K4D9Z.Norm.exists_norm` makes `g = gl H e` satisfy `K4D9Z.Hyps` for its root `(d0, k1, k2)`, so (`K4D9Z.res_root`)
`g` is one of the labelled survivors `SV d0 k1 k2`. Helpers `lsum_range` … `two_inK_le` copied from K4D10Z.Bridge.
-/

@[expose] public section
namespace K4D9B.E9
open SimpleGraph KGen K4D10F K4D10S.CS K4D9Z

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem lsum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, lsum_range f n]; simp

theorem llen_filter (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ((Finset.range n).filter (fun j => p j = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]

open Classical in
/-- `g` of a labelling: `g a b` iff `a, b < 9` and `e a ~ e b` in `H` -/
noncomputable def gl (H : SimpleGraph V) (e : ℕ → V) (a b : ℕ) : Bool :=
  if a < 9 ∧ b < 9 ∧ H.Adj (e a) (e b) then true else false

theorem gl_true {H : SimpleGraph V} {e : ℕ → V} {a b : ℕ} : gl H e a b = true ↔ a < 9 ∧ b < 9 ∧ H.Adj (e a) (e b) := by
  unfold gl; split_ifs with h <;> simp [h]

/-- bit mask of a predicate on `0..n-1` -/
def mkN (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mkN p n ||| (if p n then 2 ^ n else 0)

theorem mkN_lt (p : ℕ → Bool) : ∀ n, mkN p n < 2 ^ n
  | 0 => by simp [mkN]
  | n + 1 => by
    unfold mkN
    have ih := mkN_lt p n
    have h2 : (if p n then 2 ^ n else 0) < 2 ^ (n + 1) := by
      split_ifs <;> simp [Nat.pow_succ] <;> omega
    exact Nat.or_lt_two_pow (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))) h2

theorem testBit_mkN (p : ℕ → Bool) : ∀ n q, (mkN p n).testBit q = true ↔ q < n ∧ p q = true
  | 0, q => by simp [mkN]
  | n + 1, q => by
    unfold mkN
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_mkN p n q]
    by_cases hp : p n = true
    · rw [if_pos hp, Nat.testBit_two_pow]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · have : n = q := by simpa using h
          subst this; exact ⟨by omega, hp⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge q n with h | h
        · exact Or.inl ⟨h, h2⟩
        · right; have : n = q := by omega
          simp [this]
    · rw [if_neg hp, Nat.zero_testBit]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · exact absurd h (by decide)
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge q n with h | h
        · exact Or.inl ⟨h, h2⟩
        · have : q = n := by omega
          subst this; exact absurd h2 hp

open Classical in
/-- the Q-neighbourhood mask of a vertex -/
noncomputable def nb (e : ℕ → V) (G : SimpleGraph V) (x : V) : ℕ :=
  mkN (fun j => if G.Adj x (e j) then true else false) 9

theorem nb_bit (e : ℕ → V) (G : SimpleGraph V) (x : V) (q : ℕ) :
    (nb e G x).testBit q = true ↔ q < 9 ∧ G.Adj x (e q) := by
  unfold nb; rw [testBit_mkN]
  by_cases h : G.Adj x (e q) <;> simp [h]

theorem nb_lt (e : ℕ → V) (G : SimpleGraph V) (x : V) : nb e G x < 512 := mkN_lt _ 9

/-- edges of `g` among the 7 listed vertices, as a pair count -/
theorem ec7f_eq (f : ℕ → ℕ → Bool) (c : List ℕ) :
    ec7f f c = ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => p.1 < p.2 ∧ f (c.getD p.1 0) (c.getD p.2 0) = true)).card := by
  unfold ec7f
  rw [lsum_range, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [llen_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : f (c.getD i 0) (c.getD j 0) = true <;> simp [h1, h2]

section lab
variable (Q : Finset V) (e : ℕ → V) (heQ : ∀ i < 9, e i ∈ Q) (heinj : ∀ i < 9, ∀ j < 9, e i = e j → i = j)
  (hesurj : ∀ v ∈ Q, ∃ i < 9, e i = v)
include heQ heinj hesurj

theorem count (P : V → Prop) [DecidablePred P] :
    (Q.filter P).card = ((List.range 9).filter (fun j => decide (P (e j)))).length := by
  rw [llen_filter]
  have : Q.filter P = ((Finset.range 9).filter (fun j => decide (P (e j)) = true)).image e := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩; exact ⟨heQ i hi, hp⟩
  rw [this, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact heinj i hi.1 j hj.1 h

theorem degg_gl (H : SimpleGraph V) [DecidableRel H.Adj] (j : ℕ) (hj : j < 9) :
    degg (gl H e) j = (Q.filter (H.Adj (e j))).card := by
  rw [count Q e heQ heinj hesurj]
  unfold degg; congr 1
  refine List.filter_congr (fun w hw => ?_)
  have hw9 := List.mem_range.1 hw
  apply Bool.eq_iff_iff.2
  rw [gl_true, decide_eq_true_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hj, hw9, h⟩⟩

theorem sum_Q (f : V → ℕ) : ∑ v ∈ Q, f v = ∑ j ∈ Finset.range 9, f (e j) := by
  have : Q = (Finset.range 9).image e := by
    ext v; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hv; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact heQ i hi
  rw [this, Finset.sum_image]
  intro i hi j hj h
  exact heinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h

theorem two_inK_le (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    [DecidableRel (edgeInducedGraph G C hC).Adj] :
    2 * (inK C Q).card ≤ degsum (gl (edgeInducedGraph G C hC) e) := by
  set H := edgeInducedGraph G C hC
  have hEq : inK C Q = inducedEdges H Q := by
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [inK, inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rfl
  rw [hEq]
  refine (two_le_sum H Q).trans ?_
  refine (Finset.sum_le_sum (fun x _ => K4D10W.edgesAt_le H Q x)).trans (le_of_eq ?_)
  rw [sum_Q Q e heQ heinj hesurj, degsum, lsum_range]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [degg_gl Q e heQ heinj hesurj H j (Finset.mem_range.1 hj)]

theorem nod7_of (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    [DecidableRel (edgeInducedGraph G C hC).Adj]
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c : List ℕ) (hlen : c.length = 7) (hnd : nodupB c = true) (hlt : ∀ x ∈ c, x < 9) :
    ec7f (gl (edgeInducedGraph G C hC) e) c ≤ 17 := by
  have hnd' := K4D10M.nodup_of_nodupB c hnd
  set K := (c.map e).toFinset with hK
  have hmap : (c.map e).Nodup := hnd'.map_on (fun y hy z hz h => heinj y (hlt y hy) z (hlt z hz) h)
  have hKc : K.card = 7 := by rw [hK, List.toFinset_card_of_nodup hmap, List.length_map, hlen]
  refine le_trans ?_ (hsp K hKc)
  rw [ec7f_eq]
  have hget : ∀ i, i < 7 → c.getD i 0 ∈ c := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  refine Finset.card_le_card_of_injOn (fun p => s(e (c.getD p.1 0), e (c.getD p.2 0))) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hp
    obtain ⟨⟨h1, h2⟩, -, hg⟩ := hp
    obtain ⟨-, -, hadj⟩ := gl_true.1 hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨hadj, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rw [hK, List.mem_toFinset, List.mem_map]
    rcases hv with rfl | rfl
    · exact ⟨_, hget _ h1, rfl⟩
    · exact ⟨_, hget _ h2, rfl⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hplt, -⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqlt, -⟩ := hq
    have hidx : ∀ i j, i < 7 → j < 7 → e (c.getD i 0) = e (c.getD j 0) → i = j := by
      intro i j hi hj h
      have h1 := heinj _ (hlt _ (hget i hi)) _ (hlt _ (hget j hj)) h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.getD_some] at h1
      exact (List.Nodup.getElem_inj_iff hnd').1 h1
    simp only [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hidx _ _ hp1 hq1 h1) (hidx _ _ hp2 hq2 h2)
    · have := hidx _ _ hp1 hq2 h1; have := hidx _ _ hp2 hq1 h2; omega

end lab


/-- **stage 1 of Bank9**: a 7-sparse 9-set with ≥ 19 C-edges is a labelled K4D9Z survivor -/
theorem stage9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 9) (h19 : 19 ≤ (inK C Q).card) :
    ∃ (e : ℕ → V) (d0 k1 k2 : ℕ), 1 ≤ d0 ∧ d0 ≤ 8 ∧ k1 + 1 ≤ d0 ∧ k2 + d0 ≤ 8 ∧
      (∀ i < 9, e i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e i = e j → i = j) ∧ (∀ v ∈ Q, ∃ i < 9, e i = v) ∧
      Res (gl (edgeInducedGraph G C hC.1) e) (SV d0 k1 k2) := by
  classical
  set H := edgeInducedGraph G C hC.1 with hH
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  have hE : ∃ v ∈ Q, ∃ w ∈ Q, H.Adj v w := by
    have : 0 < (inK C Q).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 this
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w => exact ⟨v, hall v (Sym2.mem_mk_left v w), w, hall w (Sym2.mem_mk_right v w), hxC⟩
  obtain ⟨e, d0, k1, k2, h1, h8, hk1, hk2, heQ, heinj, hesurj, hpat0, hpat1, hdg⟩ :=
    K4D9Z.Norm.exists_norm H Q hQ hE
  set g := gl H e with hg
  have hgC : ∀ a b, g a b = true → H.Adj (e a) (e b) := fun a b h => (gl_true.1 h).2.2
  have hgE : ∀ a b, g a b = true → G.Adj (e a) (e b) := fun a b h => hsc.1 (hgC a b h)
  have h2e : 2 * (inK C Q).card ≤ degsum g := two_inK_le Q e heQ heinj hesurj G C hC.1
  have hdegg : ∀ j, j < 9 → degg g j = (Q.filter (H.Adj (e j))).card := fun j hj => degg_gl Q e heQ heinj hesurj H j hj
  have hHyps : Hyps g (geOf d0 k1 k2) (PpOf d0 k1 k2) (PmOf d0 k1 k2) := by
    refine ⟨fun a b => ?_, fun a => ?_, ?_, ?_, by omega, fun c hlen hnd hlt => nod7_of Q e heQ heinj hesurj G C hC.1 hsp c hlen hnd hlt, ?_, ?_⟩
    · apply Bool.eq_iff_iff.2; rw [gl_true, gl_true]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    · cases h : g a a with
      | false => rfl
      | true => exact absurd (gl_true.1 h).2.2 (H.loopless.irrefl _)
    · intro c hlen hnd hlt hcyc
      apply hfree
      rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hlen <;> try omega
      have hnd' := K4D10M.nodup_of_nodupB _ hnd
      have hl : ∀ y ∈ [a0, a1, a2, a3, a4, a5, a6, a7], y < 9 := hlt
      have hm := hnd'.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
      simp only [List.map_cons, List.map_nil] at hm
      exact K4D10M.c8_list G _ _ _ _ _ _ _ _ hm (hgE _ _ (hcyc 0 (by omega))) (hgE _ _ (hcyc 1 (by omega)))
        (hgE _ _ (hcyc 2 (by omega))) (hgE _ _ (hcyc 3 (by omega))) (hgE _ _ (hcyc 4 (by omega)))
        (hgE _ _ (hcyc 5 (by omega))) (hgE _ _ (hcyc 6 (by omega))) (hgE _ _ (hcyc 7 (by omega)))
    · intro p hp
      have hb := (List.mem_filter.1 hp).2
      have hb' := hb
      simp only [geB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      refine ⟨hb'.1.1, hb'.1.2, ?_⟩
      rw [hdegg _ hb'.1.1, hdegg _ hb'.1.2]
      exact hdg _ hb'.1.1 _ hb'.1.2 hb
    · intro p hp
      have hb := (List.mem_filter.1 hp).2
      simp only [PpB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rw [gl_true]
      rcases hb with ⟨⟨⟨h0, h1b⟩, hbd⟩, hb9⟩ | ⟨⟨⟨h0, h2b⟩, hb9⟩, hn⟩
      · rw [h0]; exact ⟨by omega, hb9, (hpat0 _ hb9).2 ⟨h1b, hbd⟩⟩
      · rw [h0]; exact ⟨by omega, hb9, (hpat1 _ hb9 h2b).2 hn⟩
    · intro p hp
      have hb := (List.mem_filter.1 hp).2
      simp only [PmB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hb
      cases hgp : g p.1 p.2 with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨-, hb9, hadj⟩ := gl_true.1 hgp
        rcases hb with ⟨⟨h0, hdb⟩, -⟩ | ⟨⟨⟨h0, h2b⟩, -⟩, hn⟩
        · rw [h0] at hadj; have := (hpat0 _ hb9).1 hadj; omega
        · rw [h0] at hadj; have := (hpat1 _ hb9 h2b).1 hadj; rw [hn] at this; exact absurd this (by decide)
  exact ⟨e, d0, k1, k2, h1, h8, hk1, hk2, heQ, heinj, hesurj, res_root d0 k1 k2 h1 h8 hk1 hk2 g hHyps⟩

end K4D9B.E9
end
