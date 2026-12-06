module

public import K4D9B.U12.Chk
public import K4D9B.SCB
public import K4D9B.Cnt

/-!
K4D9B.U12.Sound — graph-level soundness of `chkP` (route (a') for `U_sc(12) ≤ 28`; native, Neon review pending):
a passing `chkP P H Wp R` rules out every labelled copy of `child 11 P Nb` (`Nb` a sublist of `0..10`, `|Nb| ≤ 5`,
`ecnt 11 P + |Nb| ≥ 29`) inside a strong clique of a C₈-free, Δ ≤ 9 graph (hub → `deg_imp`, pair cycle → `c8_imp`, via monotonicity of `child` in `Nb`;
residual → `scOK_sound`). Also the min-degree-vertex lemma `exists_low` (handshake).
-/

@[expose] public section
namespace K4D9B.U12
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L K4D9B.St

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem chkP_pn {P : Nat} {H : List Nat} {Wp : List (Nat × Nat × List Nat)} {R : List (List Nat)}
    (h : chkP P H Wp R = true) : ∀ y < 12, has P 11 y = false ∧ has P y 11 = false := by
  intro y hy
  simp only [chkP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.1.1 y hy
  simpa using this

theorem closed_mono {H : List Nat} {Wp : List (Nat × Nat × List Nat)} {l l' : List Nat}
    (h : closed H Wp l = true) (hs : ∀ y ∈ l, y ∈ l') : closed H Wp l' = true := by
  simp only [closed, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true] at h ⊢
  rcases h with ⟨x, hx, h⟩ | ⟨p, hp, h1, h2⟩
  · exact Or.inl ⟨x, hs x hx, h⟩
  · exact Or.inr ⟨p, hp, hs _ h1, hs _ h2⟩

/-- every sublist extension of a `go`-accepted prefix is a good leaf -/
theorem go_sound {E : Nat} {H : List Nat} {Wp : List (Nat × Nat × List Nat)} {R : List (List Nat)} :
    ∀ (L pre : List Nat), go E H Wp R pre L = true → ∀ s, s.Sublist L →
      (5 < (pre ++ s).length ∨ closed H Wp (pre ++ s) = true ∨ leaf E H Wp R (pre ++ s) = true)
  | [], pre, h, s, hs => by
    rw [List.sublist_nil.1 hs]; simp only [List.append_nil]; exact Or.inr (Or.inr h)
  | x :: l, pre, h, s, hs => by
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases hs with
    | cons _ hs => exact go_sound l pre h1 s hs
    | cons_cons _ hs =>
      rename_i s'
      have e : pre ++ x :: s' = (pre ++ [x]) ++ s' := by simp
      rw [e]
      rcases h2 with (h2 | h2) | h2
      · left; simp only [List.length_append, List.length_singleton] at h2 ⊢; omega
      · exact Or.inr (Or.inl (closed_mono h2 (fun y hy => List.mem_append_left _ hy)))
      · exact go_sound l (pre ++ [x]) h2 s' hs

theorem child_mono {P : Nat} {Nb Nb' : List Nat} (hNb : ∀ u ∈ Nb, u < 11) (hs : ∀ u ∈ Nb', u ∈ Nb)
    {x y : Nat} (hx : x < 12) (hy : y < 12) (h : has (child 11 P Nb') x y = true) :
    has (child 11 P Nb) x y = true := by
  have hNb' : ∀ u ∈ Nb', u < 16 := fun u hu => by have := hNb u (hs u hu); omega
  rw [has_child 11 (by omega) Nb' P hNb' x y (by omega) (by omega)] at h
  rw [has_child 11 (by omega) Nb P (fun u hu => by have := hNb u hu; omega) x y (by omega) (by omega)]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, hs _ h2⟩)
  · exact Or.inr (Or.inr ⟨h1, hs _ h2⟩)

/-- `Lab.c8` with only the forward edge implication -/
theorem c8_imp {G : SimpleGraph V} {e : ℕ → V} {T : ℕ} {c : List ℕ}
    (heinj : ∀ x < 12, ∀ y < 12, e x = e y → x = y)
    (hE0 : ∀ x < 12, ∀ y < 12, has T x y = true → G.Adj (e x) (e y)) (h : c8B 12 T c = true) :
    cycleGraph 8 ⊑ G := by
  simp only [c8B, witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨hl, hndB⟩, hlt⟩, hw⟩, h01⟩ := h
  have hnd := nodup_of_nodupB c hndB
  match c, hl, hnd, hlt, hw, h01 with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, hnd, hlt, hw, h01 =>
    have hl' : ∀ y ∈ [a0, a1, a2, a3, a4, a5, a6, a7], y < 12 := hlt
    have hE : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6, a7], ∀ b ∈ [a0, a1, a2, a3, a4, a5, a6, a7],
        has T a b = true → G.Adj (e a) (e b) := fun a ha b hb hab => hE0 a (hl' a ha) b (hl' b hb) hab
    have hm := hnd.map_on (f := e) (fun y hy z hz h => heinj y (hl' y hy) z (hl' z hz) h)
    simp only [List.map_cons, List.map_nil] at hm
    have w := fun i hi => hw i hi
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h01
    exact c8_list G _ _ _ _ _ _ _ _ hm (hE _ (by simp) _ (by simp) h01)
      (hE _ (by simp) _ (by simp) (by simpa using w 0 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 1 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 2 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 3 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 4 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 5 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 6 (by omega)))

/-- `Lab.deg` with only the forward edge implication -/
theorem deg_imp {G : SimpleGraph V} [DecidableRel G.Adj] {e : ℕ → V} {T v : ℕ}
    (heinj : ∀ x < 12, ∀ y < 12, e x = e y → x = y)
    (hE0 : ∀ x < 12, ∀ y < 12, has T x y = true → G.Adj (e x) (e y)) (hv : v < 12)
    (h : 9 < K4D10S.CS.deg 12 T v) : 9 < G.degree (e v) := by
  classical
  have hcount : K4D10S.CS.deg 12 T v = ((Finset.range 12).filter (fun w => has T v w = true)).card := by
    unfold K4D10S.CS.deg; rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext w; simp
  refine lt_of_lt_of_le h ?_
  rw [hcount, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn e (fun w hw => ?_) (fun a ha b hb hab => ?_)
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hw
    rw [Finset.mem_coe, mem_neighborFinset]
    exact hE0 v hv w hw.1 hw.2
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    exact heinj a ha.1 b hb.1 hab

theorem att12_false {P : Nat} {H : List Nat} {Wp : List (Nat × Nat × List Nat)} {R : List (List Nat)}
    (hchk : chkP P H Wp R = true) (hres : resOK P R)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V} {e : ℕ → V} {Nb : List ℕ}
    (hsub : Nb.Sublist (List.range 11)) (hlen : Nb.length ≤ 5) (hE : 29 ≤ ecnt 11 P + Nb.length)
    (hL : Lab 12 (edgeInducedGraph G C hC.1) Q e (child 11 P Nb)) : False := by
  simp only [chkP, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨-, hH⟩, hW⟩, hgo⟩ := hchk
  have hfree := K4D10G.Cell43.free_of G hC8
  have hle := edgeInducedGraph_le G C hC.1
  have hNb : ∀ u ∈ Nb, u < 11 := fun u hu => List.mem_range.1 (hsub.subset hu)
  have hL' := hL
  obtain ⟨-, heinj, -, hadj⟩ := hL'
  have himp : ∀ Nb' : List Nat, (∀ u ∈ Nb', u ∈ Nb) →
      ∀ x < 12, ∀ y < 12, has (child 11 P Nb') x y = true → G.Adj (e x) (e y) :=
    fun Nb' hs x hx y hy h => hle ((hadj x hx y hy).2 (child_mono hNb hs hx hy h))
  have hcl : closed H Wp Nb = true → False := by
    intro h
    simp only [closed, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true] at h
    rcases h with ⟨a, ha, haH⟩ | ⟨p, hp, h1, h2⟩
    · have hc := List.all_eq_true.1 hH a haH
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := deg_imp heinj (himp [a] (by simpa using ha)) (by omega) hc.2
      have := hdeg (e a)
      omega
    · have hc := List.all_eq_true.1 hW p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hfree (c8_imp heinj (himp [p.1, p.2.1] (by simp [h1, h2])) hc.2)
  have h := go_sound (List.range 11) [] hgo Nb hsub
  simp only [List.nil_append] at h
  rcases h with h | h | h
  · omega
  · exact hcl h
  · simp only [leaf, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · omega
    · omega
    · exact hcl h
    · obtain ⟨Am, Bm, tA, tB, pA, pB, hok⟩ := hres Nb (List.contains_iff_mem.1 h)
      obtain ⟨-, hinj, -, hadj⟩ := hL
      exact hfree (scOK_sound (K4D10G.Cell43.sc_of G C hC) hinj (fun x hx y hy hxy => (hadj x hx y hy).2 hxy) hok)

theorem pc_sum' (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) :
    K4D10M.Lad.pc H A = ∑ v ∈ A, (A.filter (H.Adj v)).card := by
  unfold K4D10M.Lad.pc
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.card_filter]

/-- a vertex of minimum `H`-degree inside `Q` has `|Q| · deg ≤ Σ deg` -/
theorem exists_low (H : SimpleGraph V) [DecidableRel H.Adj] (Q : Finset V) (hQ : Q.Nonempty) :
    ∃ v ∈ Q, Q.card * (Q.filter (H.Adj v)).card ≤ ∑ w ∈ Q, (Q.filter (H.Adj w)).card := by
  obtain ⟨v, hv, hmin⟩ := Q.exists_min_image (fun w => (Q.filter (H.Adj w)).card) hQ
  refine ⟨v, hv, ?_⟩
  have := Finset.card_nsmul_le_sum Q (fun w => (Q.filter (H.Adj w)).card) _ (fun w hw => hmin w hw)
  simpa [smul_eq_mul] using this

end K4D9B.U12
end
