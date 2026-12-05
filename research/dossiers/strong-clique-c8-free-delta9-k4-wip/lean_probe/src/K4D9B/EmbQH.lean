module

public import K4D9B.QH25
public import K4D9B.SCB
public import K4D9B.Lab
public import K4D10W.Gen
public import K4D10G.Cell43.K7

/-!
K4D9B.EmbQH — the `N`-vertex embedding bridge for the (2,5) single-component leaves (DESIGN_REST_NEON §9(a)(b);
native, Neon review pending; port of K4D10Z.Bridge's `nb`/`free_nb`/`adm_nb` to `N ≤ 16`). Setting: `|U| = 2`, `Q`
disjoint from `U` containing every C-edge that avoids `U`, and `Lab N H Q e A` (`C[Q]` is a labelled copy of `A`).
* `qh_bound`: a passing `qhOK N A … a` gives `|C| ≤ 1 + 2a + |C[Q]|` (every `x ∈ U` has a 7-path-free Q-neighbourhood,
  so `n_x ≤ a`, and no admissible pair means no C-edge from `U` leaves `U ∪ Q`).
* `deg9_bound`: a passing `deg9OK N A h0 h1 S9 … a _` gives `|C| ≤ 2a + |C[Q]|` (the C-edge `h0h1` between two
  vertices with 9 C-neighbours in `Q` forbids every C-edge outside `Q`; Q-neighbourhoods of `U` avoid `S9`).
-/

@[expose] public section
namespace K4D9B.EQ
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem llen_filter (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ((Finset.range n).filter (fun j => p j = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]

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
/-- the Q-neighbourhood mask of a vertex (labels `0..N-1`) -/
noncomputable def nb (N : ℕ) (e : ℕ → V) (G : SimpleGraph V) (x : V) : ℕ :=
  mkN (fun j => if G.Adj x (e j) then true else false) N

theorem nb_bit (N : ℕ) (e : ℕ → V) (G : SimpleGraph V) (x : V) (q : ℕ) :
    (nb N e G x).testBit q = true ↔ q < N ∧ G.Adj x (e q) := by
  unfold nb; rw [testBit_mkN]
  by_cases h : G.Adj x (e q) <;> simp [h]

theorem nb_lt (N : ℕ) (e : ℕ → V) (G : SimpleGraph V) (x : V) : nb N e G x < 2 ^ N := mkN_lt _ N

section lab
variable {N : ℕ} (Q : Finset V) (e : ℕ → V) (heQ : ∀ i < N, e i ∈ Q) (heinj : ∀ i < N, ∀ j < N, e i = e j → i = j)
  (hesurj : ∀ v ∈ Q, ∃ i < N, e i = v)
include heQ heinj hesurj

theorem count (P : V → Prop) [DecidablePred P] :
    (Q.filter P).card = ((List.range N).filter (fun j => decide (P (e j)))).length := by
  rw [llen_filter]
  have : Q.filter P = ((Finset.range N).filter (fun j => decide (P (e j)) = true)).image e := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩; exact ⟨heQ i hi, hp⟩
  rw [this, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact heinj i hi.1 j hj.1 h

theorem popc_nb (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    popc N (nb N e G x) = (Q.filter (G.Adj x)).card := by
  rw [count Q e heQ heinj hesurj]
  unfold popc; congr 1
  refine List.filter_congr (fun w hw => ?_)
  have hw9 := List.mem_range.1 hw
  apply Bool.eq_iff_iff.2
  rw [nb_bit, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw9, h⟩⟩

/-- an 8-cycle through `x ∉ Q` and a 7-vertex path of `g` -/
theorem cyc7 (G : SimpleGraph V) (g : ℕ → ℕ → Bool) (hgE : ∀ a b, a < N → b < N → g a b = true → G.Adj (e a) (e b))
    (x : V) (hx : x ∉ Q) (c : List ℕ) (hc : PathG N g 7 c)
    (h1 : G.Adj x (e (c.headD 0))) (h2 : G.Adj x (e (c.getLastD 0))) : cycleGraph 8 ⊑ G := by
  obtain ⟨hlen, hnd, hlt, hcon⟩ := hc
  have hcon' := List.all_eq_true.1 hcon
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, t⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hnd' := K4D9B.nodupB_nodup _ hnd
  have hl : ∀ y ∈ [a0, a1, a2, a3, a4, a5, a6], y < N := hlt
  have hm := hnd'.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
  have hxn : x ∉ [a0, a1, a2, a3, a4, a5, a6].map e := by
    intro h; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hx (heQ y (hl y hy))
  have hnd8 : (x :: [a0, a1, a2, a3, a4, a5, a6].map e).Nodup := List.nodup_cons.2 ⟨hxn, hm⟩
  simp only [List.map_cons, List.map_nil] at hnd8
  have l0 := hl a0 (by simp)
  have l1 := hl a1 (by simp)
  have l2 := hl a2 (by simp)
  have l3 := hl a3 (by simp)
  have l4 := hl a4 (by simp)
  have l5 := hl a5 (by simp)
  have l6 := hl a6 (by simp)
  have e01 : g a0 a1 = true := hcon' 0 (by simp)
  have e12 : g a1 a2 = true := hcon' 1 (by simp)
  have e23 : g a2 a3 = true := hcon' 2 (by simp)
  have e34 : g a3 a4 = true := hcon' 3 (by simp)
  have e45 : g a4 a5 = true := hcon' 4 (by simp)
  have e56 : g a5 a6 = true := hcon' 5 (by simp)
  exact K4D10M.c8_list G x (e a0) (e a1) (e a2) (e a3) (e a4) (e a5) (e a6) hnd8 h1 (hgE _ _ l0 l1 e01)
    (hgE _ _ l1 l2 e12) (hgE _ _ l2 l3 e23) (hgE _ _ l3 l4 e34) (hgE _ _ l4 l5 e45) (hgE _ _ l5 l6 e56) h2.symm

/-- an 8-cycle `x w` + a 6-vertex path of `g` -/
theorem cyc6 (G : SimpleGraph V) (g : ℕ → ℕ → Bool) (hgE : ∀ a b, a < N → b < N → g a b = true → G.Adj (e a) (e b))
    (x w : V) (hx : x ∉ Q) (hw : w ∉ Q) (hxw : G.Adj x w) (c : List ℕ) (hc : PathG N g 6 c)
    (h1 : G.Adj w (e (c.headD 0))) (h2 : G.Adj x (e (c.getLastD 0))) : cycleGraph 8 ⊑ G := by
  obtain ⟨hlen, hnd, hlt, hcon⟩ := hc
  have hcon' := List.all_eq_true.1 hcon
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hnd' := K4D9B.nodupB_nodup _ hnd
  have hl : ∀ y ∈ [a0, a1, a2, a3, a4, a5], y < N := hlt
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
  have l0 := hl a0 (by simp)
  have l1 := hl a1 (by simp)
  have l2 := hl a2 (by simp)
  have l3 := hl a3 (by simp)
  have l4 := hl a4 (by simp)
  have l5 := hl a5 (by simp)
  have e01 : g a0 a1 = true := hcon' 0 (by simp)
  have e12 : g a1 a2 = true := hcon' 1 (by simp)
  have e23 : g a2 a3 = true := hcon' 2 (by simp)
  have e34 : g a3 a4 = true := hcon' 3 (by simp)
  have e45 : g a4 a5 = true := hcon' 4 (by simp)
  exact K4D10M.c8_list G x w (e a0) (e a1) (e a2) (e a3) (e a4) (e a5) hnd8 hxw h1 (hgE _ _ l0 l1 e01)
    (hgE _ _ l1 l2 e12) (hgE _ _ l2 l3 e23) (hgE _ _ l3 l4 e34) (hgE _ _ l4 l5 e45) h2.symm

theorem free_nb (G : SimpleGraph V) (hfree : ¬ cycleGraph 8 ⊑ G) (g : ℕ → ℕ → Bool)
    (hgE : ∀ a b, a < N → b < N → g a b = true → G.Adj (e a) (e b)) (x : V) (hx : x ∉ Q) :
    FreeS N g (nb N e G x) := by
  intro p q hp hq hbp hbq _ hP
  have ap := ((nb_bit N e G x p).1 hbp).2
  have aq := ((nb_bit N e G x q).1 hbq).2
  obtain ⟨c, hc, h | h⟩ := hP
  · exact hfree (cyc7 Q e heQ heinj hesurj G g hgE x hx c hc (by rw [h.1]; exact ap) (by rw [h.2]; exact aq))
  · exact hfree (cyc7 Q e heQ heinj hesurj G g hgE x hx c hc (by rw [h.1]; exact aq) (by rw [h.2]; exact ap))

theorem adm_nb (G : SimpleGraph V) (hfree : ¬ cycleGraph 8 ⊑ G) (C2 : SimpleGraph V) (hsc : K4D10M.SC G C2)
    (g : ℕ → ℕ → Bool) (hgC : ∀ a b, a < N → b < N → g a b = true → C2.Adj (e a) (e b))
    (x w : V) (hx : x ∉ Q) (hw : w ∉ Q) (hxw : C2.Adj x w) : AdmS N g (nb N e G x) (nb N e G w) := by
  have hgE : ∀ a b, a < N → b < N → g a b = true → G.Adj (e a) (e b) := fun a b ha hb h => hsc.1 (hgC a b ha hb h)
  have hxwG : G.Adj x w := hsc.1 hxw
  refine ⟨nb_lt N e G x, nb_lt N e G w, free_nb Q e heQ heinj hesurj G hfree _ hgE x hx,
    free_nb Q e heQ heinj hesurj G hfree _ hgE w hw, ?_, ?_⟩
  · intro p q hp hq hg
    have hpq := hgC p q hp hq hg
    have hpQ := heQ p hp
    have hqQ := heQ q hq
    rcases hsc.2 x w (e p) (e q) hxw hpq with h | h | h | h | h | h | h | h
    · exact absurd (h ▸ hpQ) hx
    · exact absurd (h ▸ hqQ) hx
    · exact absurd (h ▸ hpQ) hw
    · exact absurd (h ▸ hqQ) hw
    · exact Or.inl ((nb_bit N e G x p).2 ⟨hp, h⟩)
    · exact Or.inr (Or.inr (Or.inl ((nb_bit N e G x q).2 ⟨hq, h⟩)))
    · exact Or.inr (Or.inl ((nb_bit N e G w p).2 ⟨hp, h⟩))
    · exact Or.inr (Or.inr (Or.inr ((nb_bit N e G w q).2 ⟨hq, h⟩)))
  · intro p q hp hq hbp hbq _ hP
    have ap := ((nb_bit N e G x p).1 hbp).2
    have aq := ((nb_bit N e G w q).1 hbq).2
    obtain ⟨c, hc, h | h⟩ := hP
    · exact hfree (cyc6 Q e heQ heinj hesurj G _ hgE w x hw hx hxwG.symm c hc (by rw [h.1]; exact ap)
        (by rw [h.2]; exact aq))
    · exact hfree (cyc6 Q e heQ heinj hesurj G _ hgE x w hx hw hxwG c hc (by rw [h.1]; exact aq)
        (by rw [h.2]; exact ap))

end lab

theorem inK2 (C : Finset (Sym2 V)) (hloop : ∀ v, s(v, v) ∉ C) (U : Finset V) (hU : U.card = 2) :
    (inK C U).card ≤ 1 := by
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
  have hPc : P.card = 1 := by
    show (U.sym2 \ U.image fun a => s(a, a)).card = 1
    rw [K4D10G.Cell43.pairs_card, hU]; decide
  exact (Finset.card_le_card hSP).trans hPc.le

theorem hasInv (A : ℕ) : Inv (has A) A 0 := fun _ _ _ _ => ⟨id, fun h => by simp [has] at h⟩

theorem mask_ok {N : ℕ} {S9 : List ℕ} (hM : ∀ q < N, q ∉ S9 → (2 ^ N - 1 - maskOf S9).testBit q = true)
    {S : ℕ} (hS : S < 2 ^ N) (hv : ∀ v ∈ S9, S.testBit v = false) : (S &&& (2 ^ N - 1 - maskOf S9)) = S := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and]
  cases hq : S.testBit q with
  | false => simp
  | true =>
    have hqN : q < N := by
      rcases Nat.lt_or_ge q N with h | h
      · exact h
      · rw [high_false hS h] at hq; exact absurd hq (by decide)
    have hq9 : q ∉ S9 := fun hm => by rw [hv q hm] at hq; exact absurd hq (by decide)
    rw [hM q hqN hq9]; rfl

open Classical in
theorem degA_card {N : ℕ} {H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {A : ℕ}
    (hL : Lab N H Q e A) (v : ℕ) (hv : v < N) : (Q.filter (H.Adj (e v))).card = degA N A v := by
  obtain ⟨heQ, heinj, hesurj, hadj⟩ := hL
  rw [count Q e heQ heinj hesurj]
  unfold degA; congr 1
  refine List.filter_congr (fun u hu => ?_)
  have hu := List.mem_range.1 hu
  by_cases huv : u = v
  · subst huv; simp
  · have hiff := hadj v hv u hu
    have hb : (u != v) = true := by simpa using huv
    rw [hb, Bool.true_and]
    exact Bool.eq_iff_iff.2 ⟨fun h => hiff.1 (of_decide_eq_true h), fun h => decide_eq_true (hiff.2 h)⟩

/-- **QH leaf** (|U| = 2): `|C| ≤ 1 + 2a + |C[Q]|` -/
theorem qh_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hU : U.card = 2) (Q : Finset V) (hQU : ∀ v ∈ Q, v ∉ U)
    (hQin : ∀ z ∈ C, (∀ v ∈ z, v ∉ U) → ∀ v ∈ z, v ∈ Q) {N : ℕ} (hN : N ≤ 16) {e : ℕ → V} {A : ℕ}
    (hL : Lab N (edgeInducedGraph G C hC.1) Q e A) {R7 R6 : List ℕ} {w7 w6 : List (List ℕ)} {a : ℕ}
    (hq : qhOK N A R7 R6 w7 w6 a = true) : C.card ≤ 1 + 2 * a + (inK C Q).card := by
  obtain ⟨heQ, heinj, hesurj, hadj⟩ := hL
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (G.mem_edgeSet.1 (hC.1 _ h))
  obtain ⟨hfa, hnoadm⟩ := qhOK_sound hN (hasInv A) hq
  have hgC : ∀ a b, a < N → b < N → has A a b = true → (edgeInducedGraph G C hC.1).Adj (e a) (e b) :=
    fun a b ha hb h => (hadj a ha b hb).2 h
  have hgE : ∀ a b, a < N → b < N → has A a b = true → G.Adj (e a) (e b) := fun a b ha hb h => hsc.1 (hgC a b ha hb h)
  have havQ : (C.filter fun z => ∀ v ∈ z, v ∉ U).card ≤ (inK C Q).card := Finset.card_le_card fun z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hQin z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2⟩
  have hn : ∀ x ∈ U, (extNbrs C U x).card ≤ a := by
    intro x hxU
    have hxQ : x ∉ Q := fun h => hQU x h hxU
    have hsub : extNbrs C U x ⊆ Q.filter (G.Adj x) := by
      intro w hw
      obtain ⟨-, hwU, hxw⟩ := Finset.mem_filter.1 hw
      have hxwH : (edgeInducedGraph G C hC.1).Adj x w := hxw
      refine Finset.mem_filter.2 ⟨?_, hsc.1 hxwH⟩
      by_contra hwQ
      exact hnoadm _ _ (adm_nb Q e heQ heinj hesurj G hfree _ hsc (has A) hgC x w hxQ hwQ hxwH)
    refine (Finset.card_le_card hsub).trans ?_
    rw [← popc_nb Q e heQ heinj hesurj G x]
    exact hfa _ (nb_lt N e G x) (free_nb Q e heQ heinj hesurj G hfree (has A) hgE x hxQ)
  have hsum : ∑ x ∈ U, (extNbrs C U x).card ≤ 2 * a := by
    have := Finset.sum_le_card_nsmul U (fun x => (extNbrs C U x).card) a hn
    rw [hU] at this; simpa using this
  have h2 := inK2 C hloop U hU
  have hacct := K4D10W.acct3W C U
  omega

open Classical in
/-- **Deg9SatEdge leaf** (|U| = 2): `|C| ≤ 2a + |C[Q]|` -/
theorem deg9_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hU : U.card = 2) (Q : Finset V)
    (hQU : ∀ v ∈ Q, v ∉ U) (hQin : ∀ z ∈ C, (∀ v ∈ z, v ∉ U) → ∀ v ∈ z, v ∈ Q) {N : ℕ} (hN : N ≤ 16)
    {e : ℕ → V} {A : ℕ} (hL : Lab N (edgeInducedGraph G C hC.1) Q e A) {h0 h1 : ℕ} {S9 : List ℕ}
    {w7 : List (List ℕ)} {a E : ℕ} (hd : deg9OK N A h0 h1 S9 w7 a E = true)
    (hM : ∀ q < N, q ∉ S9 → (2 ^ N - 1 - maskOf S9).testBit q = true) : C.card ≤ 2 * a + (inK C Q).card := by
  have hL' := hL
  obtain ⟨heQ, heinj, hesurj, hadj⟩ := hL
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  obtain ⟨h0N, h1N, -, hh, hm0, hm1, hS9, -, -, hfa⟩ := deg9OK_sound hN (hasInv A) hd
  have hall : ∀ v ∈ S9, ∀ w, G.Adj (e v) w → w ∈ Q := fun v hv w hw => by
    obtain ⟨hvN, hd9⟩ := hS9 v hv
    exact deg9_nbrs hsc hdeg Q (e v) (by rw [degA_card hL' v hvN, hd9]) w hw
  have hC01 : (edgeInducedGraph G C hC.1).Adj (e h0) (e h1) := (hadj h0 h0N h1 h1N).2 hh
  have hnoC : ∀ x w, x ∉ Q → w ∉ Q → ¬ (edgeInducedGraph G C hC.1).Adj x w := fun x w hx hw =>
    deg9_noC hsc Q (e h0) (e h1) (heQ h0 h0N) (heQ h1 h1N) hC01 (hall h0 hm0) (hall h1 hm1) x w hx hw
  have hIU : (inK C U).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzC, hzU⟩ := Finset.mem_filter.1 hz
    revert hzC hzU
    refine Sym2.ind (fun x w => ?_) z
    intro hzC hzU
    exact hnoC x w (fun h => hQU x h (hzU x (Sym2.mem_mk_left _ _)))
      (fun h => hQU w h (hzU w (Sym2.mem_mk_right _ _))) hzC
  have havQ : (C.filter fun z => ∀ v ∈ z, v ∉ U).card ≤ (inK C Q).card := Finset.card_le_card fun z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hQin z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2⟩
  have hgE : ∀ a b, a < N → b < N → has A a b = true → G.Adj (e a) (e b) := fun a b ha hb h =>
    hsc.1 ((hadj a ha b hb).2 h)
  have hn : ∀ x ∈ U, (extNbrs C U x).card ≤ a := by
    intro x hxU
    have hxQ : x ∉ Q := fun h => hQU x h hxU
    have hsub : extNbrs C U x ⊆ Q.filter (G.Adj x) := by
      intro w hw
      obtain ⟨-, hwU, hxw⟩ := Finset.mem_filter.1 hw
      have hxwH : (edgeInducedGraph G C hC.1).Adj x w := hxw
      refine Finset.mem_filter.2 ⟨?_, hsc.1 hxwH⟩
      by_contra hwQ
      exact hnoC x w hxQ hwQ hxwH
    refine (Finset.card_le_card hsub).trans ?_
    rw [← popc_nb Q e heQ heinj hesurj G x]
    refine hfa _ (nb_lt N e G x) (mask_ok hM (nb_lt N e G x) (fun v hv => ?_))
      (free_nb Q e heQ heinj hesurj G hfree (has A) hgE x hxQ)
    cases hb : (nb N e G x).testBit v with
    | false => rfl
    | true => exact absurd (hall v hv x ((nb_bit N e G x v).1 hb).2.symm) hxQ
  have hsum : ∑ x ∈ U, (extNbrs C U x).card ≤ 2 * a := by
    have := Finset.sum_le_card_nsmul U (fun x => (extNbrs C U x).card) a hn
    rw [hU] at this; simpa using this
  have hacct := K4D10W.acct3W C U
  omega

end K4D9B.EQ
end
