import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.SmallOrders

/-!
# Diameter-free kernel-checked refutation certificates (`Completion.Cert` without `.far`) (PR #140)

Reuses the kernel-accelerated bitmask checker `Completion.check` and invariant `Completion.Inv`
for general finite simple graphs with no diameter hypothesis: any certificate `c : Completion.Cert`
containing no `.far` leaf (`noFar c = true`) that passes `Completion.check n R ex c P A S = true`
refutes every `{C₄, C₈}`-free graph on `Fin n` with degree profile `Completion.degOf ex` matching
the initial state `(P, A, S)` (`check_sound_no_diam`, `false_of_ddInit`).

Used by `Royle15` to certify the remaining minimal-counterexample orders `10 ≤ n ≤ 15`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Completion

universe u

/-- A `{C₄, C₈}`-free simple graph on `Fin n` with exact degree profile `degOf ex` (no diameter
hypothesis). -/
structure IsDDCompletion {n : ℕ} (ex : List (ℕ × ℕ)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] : Prop where
  degree : ∀ u : Fin n, H.degree u = degOf ex u
  no4 : ¬HasCycleOfLength H 4
  no8 : ¬HasCycleOfLength H 8

/-- A search state `(P, A, S)` is refuted without any diameter assumption if no `{C₄, C₈}`-free
graph on `Fin n` with degree profile `degOf ex` matches it. -/
def RefutedNoDiam (n : ℕ) (ex : List (ℕ × ℕ)) (st : ℕ × ℕ × ℕ) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsDDCompletion ex H → Inv H st.1 st.2.1 st.2.2 → False

theorem refutedNoDiam_nil {n : ℕ} {ex : List (ℕ × ℕ)} :
    ∀ st ∈ ([] : List (ℕ × ℕ × ℕ)), RefutedNoDiam n ex st :=
  fun _ h => nomatch h

theorem refutedNoDiam_cons {n : ℕ} {ex : List (ℕ × ℕ)} {st : ℕ × ℕ × ℕ} {R : List (ℕ × ℕ × ℕ)}
    (h1 : RefutedNoDiam n ex st) (hR : ∀ x ∈ R, RefutedNoDiam n ex x) :
    ∀ x ∈ st :: R, RefutedNoDiam n ex x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact hR x hx

/-- `c` uses no `.far` (diameter) leaf. -/
noncomputable def noFar : Cert → Bool :=
  Cert.rec (motive := fun _ => Bool)
    (fun _ _ _ _ ihy ihz => and ihy ihz)
    (fun _ _ _ ih => ih)
    (fun _ _ _ _ => true)
    (fun _ _ _ _ _ _ _ _ => true)
    (fun _ _ => true)
    (fun _ _ => false)
    (fun _ => true)

private theorem noFar_split (i j : ℕ) (y z : Cert) :
    noFar (.split i j y z) = (noFar y && noFar z) := rfl

private theorem noFar_sat (u : ℕ) (l : List ℕ) (c : Cert) :
    noFar (.sat u l c) = noFar c := rfl

private theorem noFar_far (u v : ℕ) : noFar (.far u v) = false := rfl

/-- `sat_of` only uses the degree profile of `H` (not diameter). -/
private theorem inv_sat_of_dd {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {ex : List (ℕ × ℕ)} (hC : IsDDCompletion ex H) {P A S : ℕ} (hI : Inv H P A S)
    {u : Fin n} {l : List ℕ} (hlt : ∀ a ∈ l, a < n) (hnd : l.Nodup)
    (hnb : ∀ a ∈ l, pb n P u a = true) (hlen : l.length = degOf ex u) :
    Inv H P A (Nat.lor S (Nat.shiftLeft 1 u)) where
  pos := hI.pos
  neg := hI.neg
  symm := hI.symm
  sat v w hv hvw := by
    rw [tb_lor, tb_one_shiftLeft, Bool.or_eq_true, decide_eq_true_iff] at hv
    rcases hv with hv | hv
    · exact hI.sat v w hv hvw
    · have hvu : v = u := Fin.ext hv.symm
      subst hvu
      have hsub : finsetOf n l ⊆ H.neighborFinset v := by
        intro x hx
        simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [mem_neighborFinset]
        exact hI.pos v x (hnb x hx)
      have hcard : (H.neighborFinset v).card ≤ (finsetOf n l).card := by
        rw [card_neighborFinset_eq_degree, hC.degree v, card_finsetOf_eq n hlt hnd, hlen]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hw : w ∈ finsetOf n l := by rw [heq, mem_neighborFinset]; exact hvw
      simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hnb w hw

/-- **Soundness of `Completion.check` without diameter.** Any `.far`-free certificate passing
`Completion.check` refutes the state `(P, A, S)` for all `{C₄, C₈}`-free graphs on `Fin n` with
degree profile `degOf ex`. -/
theorem check_sound_no_diam {n : ℕ} {R : List (ℕ × ℕ × ℕ)} {ex : List (ℕ × ℕ)}
    (hR : ∀ st ∈ R, RefutedNoDiam n ex st) :
    ∀ (c : Cert) (P A S : ℕ), noFar c = true → check n R ex c P A S = true →
      RefutedNoDiam n ex (P, A, S) := by
  intro c
  induction c with
  | split i j y z ihy ihz =>
    intro P A S hnf hc H _ hC hI
    rw [noFar_split, Bool.and_eq_true] at hnf
    rw [check_split] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨hi, hj⟩, hy, hz⟩ := hc
    by_cases hij : H.Adj ⟨i, hi⟩ ⟨j, hj⟩
    · exact ihy _ _ _ hnf.1 hy H hC (hI.addPair_pos hij)
    · exact ihz _ _ _ hnf.2 hz H hC (hI.addPair_neg hij)
  | sat u l c ih =>
    intro P A S hnf hc H _ hC hI
    rw [noFar_sat] at hnf
    rw [check_sat] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, allLt_iff, nodupB_iff, allNbr_iff,
      Nat.beq_eq, lenB_eq] at hc
    obtain ⟨⟨hu, ⟨hlt, hnd⟩, hnb, hlen⟩, hnext⟩ := hc
    exact ih _ _ _ hnf hnext H hC (inv_sat_of_dd (u := ⟨u, hu⟩) hC hI hlt hnd hnb hlen)
  | cyc4 a b c d =>
    intro P A S _ hc H _ hC hI
    rw [check_cyc4] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Bool.not_eq_true', beq_false_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd⟩, ⟨⟨hab, hbc⟩, hcd, hda⟩, hac, hbd⟩ := hc
    refine hC.no4 (hasCycleOfLength_four (a := (⟨a, ha⟩ : Fin n)) (b := ⟨b, hb⟩)
      (c := ⟨c, hc'⟩) (d := ⟨d, hd⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd)
      (hI.pos _ _ hda) ?_ ?_)
    · exact fun e => hac (Fin.val_eq_of_eq e)
    · exact fun e => hbd (Fin.val_eq_of_eq e)
  | cyc8 a b c d e f g h =>
    intro P A S _ hc H _ hC hI
    rw [check_cyc8] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, nodupB_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd, he, hf, hg, hh⟩, ⟨⟨⟨hab, hbc⟩, hcd, hde⟩, ⟨hef, hfg⟩, hgh, hha⟩,
      hnd⟩ := hc
    refine hC.no8 (hasCycleOfLength_eight (v₀ := (⟨a, ha⟩ : Fin n)) (v₁ := ⟨b, hb⟩)
      (v₂ := ⟨c, hc'⟩) (v₃ := ⟨d, hd⟩) (v₄ := ⟨e, he⟩) (v₅ := ⟨f, hf⟩) (v₆ := ⟨g, hg⟩)
      (v₇ := ⟨h, hh⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd) (hI.pos _ _ hde)
      (hI.pos _ _ hef) (hI.pos _ _ hfg) (hI.pos _ _ hgh) (hI.pos _ _ hha) ?_)
    exact List.Nodup.of_map Fin.val hnd
  | deg u l =>
    intro P A S _ hc H _ hC hI
    rw [check_deg] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, lenB_eq] at hc
    obtain ⟨hu, hz, hlen⟩ := hc
    have hsub : H.neighborFinset ⟨u, hu⟩ ⊆ finsetOf n l := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hp := poss_sound hI hw
      have h0 : tb (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) w = false := by
        rw [hz, tb_zero]
      rw [tb_land, tb_xor, tb_fullM, hp] at h0
      simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tb_listMask]
      simpa [w.isLt] using h0
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hC.degree ⟨u, hu⟩] at hcard
    change degOf ex u ≤ (finsetOf n l).card at hcard
    have := card_finsetOf_le n l
    omega
  | far u v =>
    intro P A S hnf
    rw [noFar_far] at hnf
    exact nomatch hnf
  | hole k =>
    intro P A S _ hc
    rw [check_hole] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, lenR_eq] at hc
    obtain ⟨hk, h1, h2, h3⟩ := hc
    have hmem := nth_mem R k hk
    have : ((P, A, S) : ℕ × ℕ × ℕ) = nth R k := by rw [h1, h2, h3]
    rw [this]
    exact hR _ hmem

/-- Build a pair mask from a list of unordered pairs over `Fin n`. -/
noncomputable def pairListMask (n : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun e _ ih => addPair n ih e.1 e.2) L

theorem pb_pairListMask {n : ℕ} (L : List (ℕ × ℕ))
    (hL : ∀ e ∈ L, e.1 < n ∧ e.2 < n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    pb n (pairListMask n L) a b = true ↔ (a, b) ∈ L ∨ (b, a) ∈ L := by
  induction L with
  | nil => simp [pairListMask, pb, tb_zero]
  | cons e r ih =>
    have he := hL e (List.mem_cons_self ..)
    have hr : ∀ x ∈ r, x.1 < n ∧ x.2 < n := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    change pb n (addPair n (pairListMask n r) e.1 e.2) a b = true ↔ _
    rw [pb_addPair _ he.1 he.2 ha hb, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, ih hr]
    rcases e with ⟨u, v⟩
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inr h))

/-- Initial state `(P, A, 0)` built directly from an edge list `E` and non-edge list `NonE` on
`Fin n`. -/
noncomputable def ddInit (n : ℕ) (E NonE : List (ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  (pairListMask n E, pairListMask n NonE, 0)

theorem ddInit_inv {n : ℕ} {H : SimpleGraph (Fin n)} {E NonE : List (ℕ × ℕ)}
    (hEr : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hNr : ∀ e ∈ NonE, e.1 < n ∧ e.2 < n)
    (hE : ∀ e ∈ E, ∀ (h1 : e.1 < n) (h2 : e.2 < n), H.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩)
    (hN : ∀ e ∈ NonE, ∀ (h1 : e.1 < n) (h2 : e.2 < n), ¬H.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) :
    Inv H (ddInit n E NonE).1 (ddInit n E NonE).2.1 (ddInit n E NonE).2.2 where
  pos a b hab := by
    rcases (pb_pairListMask E hEr a.isLt b.isLt).mp hab with h | h
    · exact hE (a.1, b.1) h a.isLt b.isLt
    · exact (hE (b.1, a.1) h b.isLt a.isLt).symm
  neg a b hab := by
    rcases (pb_pairListMask NonE hNr a.isLt b.isLt).mp hab with h | h
    · exact hN (a.1, b.1) h a.isLt b.isLt
    · exact fun hadj => hN (b.1, a.1) h b.isLt a.isLt hadj.symm
  symm a b hab := by
    dsimp only [ddInit] at hab ⊢
    rw [pb_pairListMask E hEr a.isLt b.isLt] at hab
    rw [pb_pairListMask E hEr b.isLt a.isLt]
    exact hab.symm
  sat _ _ h _ := by simp [ddInit, tb_zero] at h

/-- **Graph refutation from a diameter-free certificate.** Given a `{C₄, C₈}`-free graph `G` on `V`,
a bijection `e : Fin n ≃ V` with degree profile `degOf ex`, initial edges `E`, and initial non-edges
`NonE`, a diameter-free refutation of `ddInit n E NonE` yields `False`. -/
theorem false_of_ddInit {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {ex : List (ℕ × ℕ)} {E NonE : List (ℕ × ℕ)}
    (e : Fin n ≃ V)
    (hdeg : ∀ i : Fin n, G.degree (e i) = degOf ex i)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    (hEr : ∀ p ∈ E, p.1 < n ∧ p.2 < n) (hNr : ∀ p ∈ NonE, p.1 < n ∧ p.2 < n)
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < n) (h2 : p.2 < n), G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (hN : ∀ p ∈ NonE, ∀ (h1 : p.1 < n) (h2 : p.2 < n), ¬G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (href : RefutedNoDiam n ex (ddInit n E NonE)) : False := by
  let H : SimpleGraph (Fin n) := G.comap e
  let iso : H ≃g G := comapIso G e
  have hC : IsDDCompletion ex H :=
    { degree i := by rw [← iso.degree_eq i]; exact hdeg i
      no4 h := no4 ((hasCycleOfLength_iff_of_iso iso).mp h)
      no8 h := no8 ((hasCycleOfLength_iff_of_iso iso).mp h) }
  exact href H hC (ddInit_inv hEr hNr hE hN)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
