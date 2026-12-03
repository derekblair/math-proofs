module

public import K4D10Z.Norm
public import K4D10Z.Surv
public import K4D10Y.Stmt
public import K4D10G.Cell43.Setup
public import K4D10M.SL
public import K4D10M.Bridge
public import K4D10W.Gen
public import K4D10F.Cell51
public import K4D10G.Cell43.K7

/-!
K4D10Z.Bridge — from `Big34_9`'s hypotheses to the certificate (native, Neon review pending).
`big34_9_of`: if every normalised 9-vertex C-graph satisfying `Hyps` for some root `(d0, k1, k2)` has `Res` (QH or one of
the three survivors), then `Big34_9 G C hC` for every C₈-free `G` of maximum degree ≤ 10.
* QH branch: no admissible pair ⇒ no C-edge from `U` leaves `U ∪ Q`, so `n_x ≤ popc S_x ≤ a` and
  `|C| ≤ 3 + 3a + e(C[Q]) ≤ 3 + (92 − degsum)/2 + degsum/2 = 49`.
* survivor branch: `n_x ≥ 8`; a vertex `x ∈ U` missing a hub `h` has `≤ 3` Q-neighbours (F1), so `≥ 5` W-neighbours,
  each adjacent to `h` (F2), and `deg h ≥ 7 + 5`; otherwise hub 0 (Q-degree 8) is adjacent to all of `U`: `deg ≥ 11`.
-/

@[expose] public section
namespace K4D10Z.Br
open SimpleGraph KGen K4D10F K4D10S.CS K4D10Z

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

/-- an 8-cycle through `x ∉ Q` and a 7-vertex path of `g` -/
theorem cyc7 (G : SimpleGraph V) (g : ℕ → ℕ → Bool) (hgE : ∀ a b, g a b = true → G.Adj (e a) (e b))
    (x : V) (hx : x ∉ Q) (c : List ℕ) (hc : K4D10Z.PathG g 7 c)
    (h1 : G.Adj x (e (c.headD 0))) (h2 : G.Adj x (e (c.getLastD 0))) : cycleGraph 8 ⊑ G := by
  obtain ⟨hlen, hnd, hlt, hcon⟩ := hc
  have hcon' := List.all_eq_true.1 hcon
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, t⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hnd' := K4D10M.nodup_of_nodupB _ hnd
  have hl : ∀ y ∈ [a0, a1, a2, a3, a4, a5, a6], y < 9 := hlt
  have hm := hnd'.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
  have hxn : x ∉ [a0, a1, a2, a3, a4, a5, a6].map e := by
    intro h; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hx (heQ y (hl y hy))
  have hnd8 : (x :: [a0, a1, a2, a3, a4, a5, a6].map e).Nodup := List.nodup_cons.2 ⟨hxn, hm⟩
  simp only [List.map_cons, List.map_nil] at hnd8
  have e01 : g a0 a1 = true := hcon' 0 (by simp)
  have e12 : g a1 a2 = true := hcon' 1 (by simp)
  have e23 : g a2 a3 = true := hcon' 2 (by simp)
  have e34 : g a3 a4 = true := hcon' 3 (by simp)
  have e45 : g a4 a5 = true := hcon' 4 (by simp)
  have e56 : g a5 a6 = true := hcon' 5 (by simp)
  exact K4D10M.c8_list G x (e a0) (e a1) (e a2) (e a3) (e a4) (e a5) (e a6) hnd8 h1 (hgE _ _ e01) (hgE _ _ e12)
    (hgE _ _ e23) (hgE _ _ e34) (hgE _ _ e45) (hgE _ _ e56) h2.symm

/-- an 8-cycle `x a` + a 6-vertex path of `g` -/
theorem cyc6 (G : SimpleGraph V) (g : ℕ → ℕ → Bool) (hgE : ∀ a b, g a b = true → G.Adj (e a) (e b))
    (x w : V) (hx : x ∉ Q) (hw : w ∉ Q) (hxw : G.Adj x w) (c : List ℕ) (hc : K4D10Z.PathG g 6 c)
    (h1 : G.Adj w (e (c.headD 0))) (h2 : G.Adj x (e (c.getLastD 0))) : cycleGraph 8 ⊑ G := by
  obtain ⟨hlen, hnd, hlt, hcon⟩ := hc
  have hcon' := List.all_eq_true.1 hcon
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hnd' := K4D10M.nodup_of_nodupB _ hnd
  have hl : ∀ y ∈ [a0, a1, a2, a3, a4, a5], y < 9 := hlt
  have hm := hnd'.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
  have hwn : w ∉ [a0, a1, a2, a3, a4, a5].map e := by
    intro h; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hw (heQ y (hl y hy))
  have hxn : x ∉ w :: [a0, a1, a2, a3, a4, a5].map e := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact G.ne_of_adj hxw h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hx (heQ y (hl y hy))
  have hnd8 : (x :: w :: [a0, a1, a2, a3, a4, a5].map e).Nodup :=
    List.nodup_cons.2 ⟨hxn, List.nodup_cons.2 ⟨hwn, hm⟩⟩
  simp only [List.map_cons, List.map_nil] at hnd8
  have e01 : g a0 a1 = true := hcon' 0 (by simp)
  have e12 : g a1 a2 = true := hcon' 1 (by simp)
  have e23 : g a2 a3 = true := hcon' 2 (by simp)
  have e34 : g a3 a4 = true := hcon' 3 (by simp)
  have e45 : g a4 a5 = true := hcon' 4 (by simp)
  exact K4D10M.c8_list G x w (e a0) (e a1) (e a2) (e a3) (e a4) (e a5) hnd8 hxw h1 (hgE _ _ e01) (hgE _ _ e12)
    (hgE _ _ e23) (hgE _ _ e34) (hgE _ _ e45) h2.symm

theorem popc_nb (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : popc (nb e G x) = (Q.filter (G.Adj x)).card := by
  rw [count Q e heQ heinj hesurj]
  unfold popc; congr 1
  refine List.filter_congr (fun w hw => ?_)
  have hw9 := List.mem_range.1 hw
  apply Bool.eq_iff_iff.2
  rw [nb_bit, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw9, h⟩⟩

theorem free_nb (G : SimpleGraph V) (hfree : ¬ cycleGraph 8 ⊑ G) (g : ℕ → ℕ → Bool)
    (hgE : ∀ a b, g a b = true → G.Adj (e a) (e b)) (x : V) (hx : x ∉ Q) : FreeS g (nb e G x) := by
  intro p q hp hq hbp hbq _ hP
  have ap := ((nb_bit e G x p).1 hbp).2
  have aq := ((nb_bit e G x q).1 hbq).2
  obtain ⟨c, hc, h | h⟩ := hP
  · exact hfree (cyc7 Q e heQ heinj hesurj G g hgE x hx c hc (by rw [h.1]; exact ap) (by rw [h.2]; exact aq))
  · exact hfree (cyc7 Q e heQ heinj hesurj G g hgE x hx c hc (by rw [h.1]; exact aq) (by rw [h.2]; exact ap))

theorem adm_nb (G : SimpleGraph V) (hfree : ¬ cycleGraph 8 ⊑ G) (C2 : SimpleGraph V) (hsc : K4D10M.SC G C2)
    (hgC : ∀ a b, gl C2 e a b = true → C2.Adj (e a) (e b))
    (x w : V) (hx : x ∉ Q) (hw : w ∉ Q) (hxw : C2.Adj x w) : AdmS (gl C2 e) (nb e G x) (nb e G w) := by
  have hgE : ∀ a b, gl C2 e a b = true → G.Adj (e a) (e b) := fun a b h => hsc.1 (hgC a b h)
  have hxwG : G.Adj x w := hsc.1 hxw
  refine ⟨nb_lt e G x, nb_lt e G w, free_nb Q e heQ heinj hesurj G hfree _ hgE x hx,
    free_nb Q e heQ heinj hesurj G hfree _ hgE w hw, ?_, ?_⟩
  · intro p q hp hq hg
    have hpq := hgC p q hg
    have hpQ := heQ p hp; have hqQ := heQ q hq
    rcases hsc.2 x w (e p) (e q) hxw hpq with h | h | h | h | h | h | h | h
    · exact absurd (h ▸ hpQ) hx
    · exact absurd (h ▸ hqQ) hx
    · exact absurd (h ▸ hpQ) hw
    · exact absurd (h ▸ hqQ) hw
    · exact Or.inl ((nb_bit e G x p).2 ⟨hp, h⟩)
    · exact Or.inr (Or.inr (Or.inl ((nb_bit e G x q).2 ⟨hq, h⟩)))
    · exact Or.inr (Or.inl ((nb_bit e G w p).2 ⟨hp, h⟩))
    · exact Or.inr (Or.inr (Or.inr ((nb_bit e G w q).2 ⟨hq, h⟩)))
  · intro p q hp hq hbp hbq _ hP
    have ap := ((nb_bit e G x p).1 hbp).2
    have aq := ((nb_bit e G w q).1 hbq).2
    obtain ⟨c, hc, h | h⟩ := hP
    · -- head p (x side), last q (w side): cycle w x? use x w with reversed roles
      exact hfree (cyc6 Q e heQ heinj hesurj G _ hgE w x hw hx hxwG.symm c hc (by rw [h.1]; exact ap)
        (by rw [h.2]; exact aq))
    · exact hfree (cyc6 Q e heQ heinj hesurj G _ hgE x w hx hw hxwG c hc (by rw [h.1]; exact aq)
        (by rw [h.2]; exact ap))

end lab

theorem inK3 (C : Finset (Sym2 V)) (hloop : ∀ v, s(v, v) ∉ C) (U : Finset V) (hU : U.card = 3) : (inK C U).card ≤ 3 := by
  classical
  let P := U.sym2 \ U.image fun a => s(a, a)
  have hSP : inK C U ⊆ P := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hall v (Sym2.mem_mk_left v w),
        hall w (Sym2.mem_mk_right v w)⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hxC
  have hPc : P.card = 3 := by
    show (U.sym2 \ U.image fun a => s(a, a)).card = 3
    rw [K4D10G.Cell43.pairs_card, hU]; decide
  exact (Finset.card_le_card hSP).trans hPc.le

set_option maxHeartbeats 1000000 in
theorem big34_9_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10)
    (hres : ∀ d0 k1 k2, 1 ≤ d0 → d0 ≤ 8 → k1 + 1 ≤ d0 → k2 + d0 ≤ 8 → ∀ g : ℕ → ℕ → Bool,
      Hyps g (geOf d0 k1 k2) (PpOf d0 k1 k2) (PmOf d0 k1 k2) → Res g survs) :
    K4D10Y.Big34_9 G C hC := by
  classical
  intro U hU _ _ Q hQ hQU hQin h20
  set H := edgeInducedGraph G C hC.1 with hH
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (G.mem_edgeSet.1 (hC.1 _ h))
  -- avoid ≤ e(C[Q])
  have havQ : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ (inK C Q).card := Finset.card_le_card fun e he =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, hQin e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2⟩
  have hE : ∃ v ∈ Q, ∃ w ∈ Q, H.Adj v w := by
    have : 0 < (inK C Q).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 this
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w => exact ⟨v, hall v (Sym2.mem_mk_left v w), w, hall w (Sym2.mem_mk_right v w), hxC⟩
  obtain ⟨e, d0, k1, k2, h1, h8, hk1, hk2, heQ, heinj, hesurj, hpat0, hpat1, hdg⟩ :=
    K4D10Z.Norm.exists_norm H Q hQ hE
  set g := gl H e with hg
  have hgC : ∀ a b, g a b = true → H.Adj (e a) (e b) := fun a b h => (gl_true.1 h).2.2
  have hgE : ∀ a b, g a b = true → G.Adj (e a) (e b) := fun a b h => hsc.1 (hgC a b h)
  have h2e : 2 * (inK C Q).card ≤ degsum g := two_inK_le Q e heQ heinj hesurj G C hC.1
  have hdegg : ∀ j, j < 9 → degg g j = (Q.filter (H.Adj (e j))).card := fun j hj => degg_gl Q e heQ heinj hesurj H j hj
  -- Hyps
  have hHyps : Hyps g (geOf d0 k1 k2) (PpOf d0 k1 k2) (PmOf d0 k1 k2) := by
    refine ⟨fun a b => ?_, fun a => ?_, ?_, ?_, by omega, ?_, ?_⟩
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
  have hacct := K4D10W.acct3W C U
  have hext_deg : ∀ x, (extNbrs C U x).card ≤ 10 := fun x => (K4D10W.ext_le_degW G C hC.1 U x).trans (hdeg x)
  rcases hres d0 k1 k2 h1 h8 hk1 hk2 g hHyps with ⟨a, ha92, hfa, hnoadm⟩ | ⟨k, hk, hgk⟩
  · -- QH branch
    have hn : ∀ x ∈ U, (extNbrs C U x).card ≤ a := by
      intro x hxU
      have hxQ : x ∉ Q := fun h => hQU x h hxU
      have hsub : extNbrs C U x ⊆ Q.filter (G.Adj x) := by
        intro w hw
        obtain ⟨-, hwU, hxw⟩ := Finset.mem_filter.1 hw
        have hxwH : H.Adj x w := hxw
        refine Finset.mem_filter.2 ⟨?_, hsc.1 hxwH⟩
        by_contra hwQ
        exact hnoadm _ _ (adm_nb Q e heQ heinj hesurj G hfree H hsc hgC x w hxQ hwQ hxwH)
      refine (Finset.card_le_card hsub).trans ?_
      rw [← popc_nb Q e heQ heinj hesurj G x]
      exact hfa _ (nb_lt e G x) (free_nb Q e heQ heinj hesurj G hfree g hgE x hxQ)
    have hsum : ∑ x ∈ U, (extNbrs C U x).card ≤ 3 * a := by
      have := Finset.sum_le_card_nsmul U (fun x => (extNbrs C U x).card) a hn
      rw [hU] at this; simpa using this
    have h3 := inK3 C hloop U hU
    omega
  · -- survivor branch
    obtain ⟨hb1, hb2, hh1, hh2, hd0, hd1, hd2, hds, F1, F2⟩ := surv_facts k hk hgk
    by_contra hlt
    have hIU := K4D10W.inK_le_inducedW G C hC.1 U
    have h8n : ∀ x ∈ U, 8 ≤ (extNbrs C U x).card := by
      intro x hx
      have := Finset.add_sum_erase U (fun x => (extNbrs C U x).card) hx
      have hle := Finset.sum_le_card_nsmul (U.erase x) (fun x => (extNbrs C U x).card) 10 (fun y _ => hext_deg y)
      rw [Finset.card_erase_of_mem hx, hU] at hle
      simp only [smul_eq_mul] at hle
      omega
    have hnbr : ∀ v, (G.neighborFinset v).card ≤ 10 := fun v => by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg v
    -- a vertex x ∈ U missing hub h
    have caseA : ∀ x ∈ U, ∀ h, h < 9 → ¬ G.Adj x (e h) → 7 ≤ degg g h →
        (∀ S T, AdmS g S T → S.testBit h = true ∨ T.testBit h = true) → popc (nb e G x) ≤ 3 → False := by
      intro x hxU h hh hn hdh hcov hpop
      have hxQ : x ∉ Q := fun h' => hQU x h' hxU
      rw [popc_nb Q e heQ heinj hesurj G x] at hpop
      have hin : (extNbrs C U x).filter (· ∈ Q) ⊆ Q.filter (G.Adj x) := fun w hw => by
        obtain ⟨hw1, hwQ⟩ := Finset.mem_filter.1 hw
        exact Finset.mem_filter.2 ⟨hwQ, hsc.1 (Finset.mem_filter.1 hw1).2.2⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := extNbrs C U x) (fun w => w ∈ Q)
      have hcin := Finset.card_le_card hin
      have hout : (extNbrs C U x).filter (fun w => ¬ w ∈ Q) ⊆ (G.neighborFinset (e h)).filter (fun w => ¬ w ∈ Q) := by
        intro w hw
        obtain ⟨hw1, hwQ⟩ := Finset.mem_filter.1 hw
        have hxw : H.Adj x w := (Finset.mem_filter.1 hw1).2.2
        have hadm := adm_nb Q e heQ heinj hesurj G hfree H hsc hgC x w hxQ hwQ hxw
        rcases hcov _ _ hadm with hb | hb
        · exact absurd ((nb_bit e G x h).1 hb).2 hn
        · exact Finset.mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 ((nb_bit e G w h).1 hb).2.symm, hwQ⟩
      have hinQ : Q.filter (H.Adj (e h)) ⊆ (G.neighborFinset (e h)).filter (fun w => w ∈ Q) := fun w hw => by
        obtain ⟨hwQ, hadj⟩ := Finset.mem_filter.1 hw
        exact Finset.mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 (hsc.1 hadj), hwQ⟩
      have hsplit2 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset (e h)) (fun w => w ∈ Q)
      have := Finset.card_le_card hout
      have := Finset.card_le_card hinQ
      rw [← hdegg h hh] at this
      have := h8n x hxU
      have := hnbr (e h)
      omega
    by_cases a0 : ∀ x ∈ U, G.Adj x (e 0)
    · -- hub 0 sees all of U and 8 vertices of Q
      have hsub : U ∪ Q.filter (H.Adj (e 0)) ⊆ G.neighborFinset (e 0) := by
        intro w hw
        rcases Finset.mem_union.1 hw with hw | hw
        · exact (G.mem_neighborFinset _ _).2 (a0 w hw).symm
        · exact (G.mem_neighborFinset _ _).2 (hsc.1 (Finset.mem_filter.1 hw).2)
      have hdis : Disjoint U (Q.filter (H.Adj (e 0))) := Finset.disjoint_left.2 fun w hwU hwQ =>
        hQU w (Finset.mem_filter.1 hwQ).1 hwU
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hU, ← hdegg 0 (by decide), hd0] at this
      have := hnbr (e 0)
      omega
    · push Not at a0
      obtain ⟨x, hxU, hn0⟩ := a0
      have hxQ : x ∉ Q := fun h' => hQU x h' hxU
      have hb0 : (nb e G x).testBit 0 = false := by
        cases hb : (nb e G x).testBit 0 with
        | false => rfl
        | true => exact absurd ((nb_bit e G x 0).1 hb).2 hn0
      have hpop := F1 _ (nb_lt e G x) (free_nb Q e heQ heinj hesurj G hfree g hgE x hxQ) (Or.inl hb0)
      exact caseA x hxU 0 (by decide) hn0 (by omega) (fun S T h => (F2 S T h).1) hpop

end K4D10Z.Br
end
