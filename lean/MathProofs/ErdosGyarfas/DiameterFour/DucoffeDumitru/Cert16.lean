import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Cert

/-!
# Diameter-free kernel-checked refutation certificates with `C₁₆` leaves (`DDCert`) (PR #140)

Extends the diameter-free certificate framework of `Cert.lean` with a `.cyc16` leaf constructor
checking `16`-cycles (`HasCycleOfLength H 16`), while keeping `Completion.lean` and all prior
certificate modules completely untouched:

* `DDCert`: refutation certificate tree with constructors `split`, `sat`, `cyc4`, `cyc8`, `cyc16`,
  `deg`, and `hole` (no `.far` diameter leaf);
* `checkDD`: kernel-accelerated checker built with `DDCert.rec` and `List.rec` over `Completion`'s
  bitmask primitives;
* `IsDD16Completion`: `{C₄, C₈, C₁₆}`-free simple graph on `Fin n` with exact degree profile
  `degOf ex` (no diameter hypothesis);
* `checkDD_sound` and `false_of_dd16Init`: soundness of `checkDD` against `IsDD16Completion`.

Used by `Markstrom17` to certify minimal-counterexample orders `n = 16` and `n = 17`
unconditionally.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Completion

universe u

/-! ### Cycle-edge checker and generic simple-cycle construction -/

/-- Check consecutive `P`-edges along `prev → l[0] → … → l.last → first` (kernel-friendly). -/
noncomputable def pathEdgesB (n P first : ℕ) (prev : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun p => pb n P p first)
    (fun w _ ih p => and (pb n P p w) (ih w))
    l prev

/-- Check that `l` is a nonempty list whose consecutive pairs (cyclically) are `P`-edges. -/
noncomputable def cycleEdgesB (n P : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun first rest _ => pathEdgesB n P first first rest) l

private theorem pathEdgesB_nil (n P first prev : ℕ) :
    pathEdgesB n P first prev [] = pb n P prev first := rfl

private theorem pathEdgesB_cons (n P first prev w : ℕ) (r : List ℕ) :
    pathEdgesB n P first prev (w :: r) = (pb n P prev w && pathEdgesB n P first w r) := rfl

private theorem cycleEdgesB_cons (n P first : ℕ) (rest : List ℕ) :
    cycleEdgesB n P (first :: rest) = pathEdgesB n P first first rest := rfl

/-- Build a walk in `H` from `prev` through the vertices of `l` to `first`, tracking its length
and support vertex values. -/
private theorem exists_walk_of_pathEdgesB {n : ℕ} {H : SimpleGraph (Fin n)} {P A S : ℕ}
    (hI : Inv H P A S) {first : Fin n} :
    ∀ (l : List ℕ) (prev : Fin n),
      (∀ a ∈ l, a < n) →
      pathEdgesB n P first.1 prev.1 l = true →
      ∃ p : H.Walk prev first,
        p.length = l.length + 1 ∧ p.support.map Fin.val = prev.1 :: l ++ [first.1] := by
  intro l
  induction l with
  | nil =>
    intro prev _ hpe
    rw [pathEdgesB_nil] at hpe
    exact ⟨Walk.cons (hI.pos prev first hpe) Walk.nil, rfl, rfl⟩
  | cons w r ih =>
    intro prev hlt hpe
    rw [pathEdgesB_cons, Bool.and_eq_true] at hpe
    have hw : w < n := hlt w (List.mem_cons_self ..)
    have hr : ∀ a ∈ r, a < n := fun a ha => hlt a (List.mem_cons_of_mem _ ha)
    obtain ⟨q, hlen, hsup⟩ := ih ⟨w, hw⟩ hr hpe.2
    refine ⟨Walk.cons (hI.pos prev ⟨w, hw⟩ hpe.1) q, by simp [hlen], ?_⟩
    simp [Walk.support_cons, hsup]

/-- Any duplicate-free list `l` of length `≥ 3` of vertices `< n` whose cyclic consecutive pairs
are `P`-edges witnesses a simple cycle of length `l.length` in `H`. -/
theorem hasCycleOfLength_of_cycleEdgesB {n : ℕ} {H : SimpleGraph (Fin n)} {P A S : ℕ}
    (hI : Inv H P A S) {l : List ℕ} (h3 : 3 ≤ l.length)
    (hlt : ∀ a ∈ l, a < n) (hnd : l.Nodup) (hce : cycleEdgesB n P l = true) :
    HasCycleOfLength H l.length := by
  match l with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | a :: b :: c :: rest =>
    have ha : a < n := hlt a (by simp)
    have hb : b < n := hlt b (by simp)
    have hc : c < n := hlt c (by simp)
    have hrest : ∀ x ∈ rest, x < n := fun x hx => hlt x (by simp [hx])
    rw [cycleEdgesB_cons, pathEdgesB_cons, Bool.and_eq_true, pathEdgesB_cons,
      Bool.and_eq_true] at hce
    obtain ⟨hab, hbc, hcr⟩ := hce
    obtain ⟨q, hq_len, hq_sup⟩ := exists_walk_of_pathEdgesB hI (first := ⟨a, ha⟩) rest ⟨c, hc⟩
      hrest hcr
    let p : H.Walk ⟨b, hb⟩ ⟨a, ha⟩ := Walk.cons (hI.pos ⟨b, hb⟩ ⟨c, hc⟩ hbc) q
    refine ⟨⟨a, ha⟩, Walk.cons (hI.pos ⟨a, ha⟩ ⟨b, hb⟩ hab) p, ?_, ?_⟩
    · rw [Walk.cons_isCycle_iff, Walk.isPath_def]
      have hp_sup : p.support.map Fin.val = b :: c :: rest ++ [a] := by
        simp [p, Walk.support_cons, hq_sup]
      have hnd_a : a ∉ b :: c :: rest := (List.nodup_cons.mp hnd).1
      have hnd_bcr : (b :: c :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hnd_b : b ∉ c :: rest := (List.nodup_cons.mp hnd_bcr).1
      have hnd_p_map : (p.support.map Fin.val).Nodup := by
        rw [hp_sup, List.nodup_append]
        refine ⟨hnd_bcr, List.nodup_singleton a, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnd_a hx
      refine ⟨List.Nodup.of_map Fin.val hnd_p_map, ?_⟩
      intro hmem
      simp only [p, Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hq_mem
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hab_eq : a = b := Fin.val_eq_of_eq h1
          exact hnd_a (by simp [hab_eq])
        · have hac_eq : a = c := Fin.val_eq_of_eq h1
          exact hnd_a (by simp [hac_eq])
      · have hb_q : (⟨b, hb⟩ : Fin n) ∈ q.support :=
          Walk.fst_mem_support_of_mem_edges q (by simpa only [Sym2.eq_swap] using hq_mem)
        have hb_map : b ∈ q.support.map Fin.val := List.mem_map.mpr ⟨⟨b, hb⟩, hb_q, rfl⟩
        rw [hq_sup, List.mem_append, List.mem_singleton] at hb_map
        rcases hb_map with h1 | h2
        · exact hnd_b h1
        · exact hnd_a (by simp [h2])
    · simp [p, hq_len]

/-! ### `DDCert` and `checkDD` -/

/-- A `{C₄, C₈, C₁₆}`-free simple graph on `Fin n` with exact degree profile `degOf ex` (no
diameter hypothesis). -/
structure IsDD16Completion {n : ℕ} (ex : List (ℕ × ℕ)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] : Prop where
  degree : ∀ u : Fin n, H.degree u = degOf ex u
  no4 : ¬HasCycleOfLength H 4
  no8 : ¬HasCycleOfLength H 8
  no16 : ¬HasCycleOfLength H 16

/-- A search state `(P, A, S)` is refuted for `{C₄, C₈, C₁₆}`-free completions without any diameter
assumption. -/
def RefutedDD16 (n : ℕ) (ex : List (ℕ × ℕ)) (st : ℕ × ℕ × ℕ) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsDD16Completion ex H → Inv H st.1 st.2.1 st.2.2 → False

theorem refutedDD16_nil {n : ℕ} {ex : List (ℕ × ℕ)} :
    ∀ st ∈ ([] : List (ℕ × ℕ × ℕ)), RefutedDD16 n ex st :=
  fun _ h => nomatch h

theorem refutedDD16_cons {n : ℕ} {ex : List (ℕ × ℕ)} {st : ℕ × ℕ × ℕ} {R : List (ℕ × ℕ × ℕ)}
    (h1 : RefutedDD16 n ex st) (hR : ∀ x ∈ R, RefutedDD16 n ex x) :
    ∀ x ∈ st :: R, RefutedDD16 n ex x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact hR x hx

/-- Diameter-free refutation certificate with `C₄`, `C₈`, and `C₁₆` leaves. -/
inductive DDCert where
  | split (i j : ℕ) (yes no : DDCert)
  | sat (u : ℕ) (l : List ℕ) (next : DDCert)
  | cyc4 (a b c d : ℕ)
  | cyc8 (a b c d e f g h : ℕ)
  | cyc16 (l : List ℕ)
  | deg (u : ℕ) (l : List ℕ)
  | hole (k : ℕ)

/-- Kernel-accelerated checker for `DDCert`. -/
noncomputable def checkDD (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) :
    DDCert → ℕ → ℕ → ℕ → Bool :=
  DDCert.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun i j _ _ ihy ihn P A S =>
      and (and (Nat.blt i n) (Nat.blt j n))
        (and (ihy (addPair n P i j) A S) (ihn P (addPair n A i j) S)))
    (fun u l _ ih P A S =>
      and (and (Nat.blt u n) (and (and (allLt n l) (nodupB l)) (and (allNbr n P u l)
        (Nat.beq (lenB l) (degOf ex u)))))
        (ih P A (Nat.lor S (Nat.shiftLeft 1 u))))
    (fun a b c d P _ _ =>
      and (allLt n [a, b, c, d])
        (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d a)))
          (and (not (Nat.beq a c)) (not (Nat.beq b d)))))
    (fun a b c d e f g h P _ _ =>
      and (allLt n [a, b, c, d, e, f, g, h])
        (and (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d e)))
            (and (and (pb n P e f) (pb n P f g)) (and (pb n P g h) (pb n P h a))))
          (nodupB [a, b, c, d, e, f, g, h])))
    (fun l P _ _ =>
      and (Nat.beq (lenB l) 16)
        (and (allLt n l) (and (nodupB l) (cycleEdgesB n P l))))
    (fun u l P A S =>
      and (Nat.blt u n)
        (and (Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) 0)
          (Nat.blt (lenB l) (degOf ex u))))
    (fun k P A S =>
      and (Nat.blt k (lenR R))
        (and (Nat.beq P (nth R k).1)
          (and (Nat.beq A (nth R k).2.1) (Nat.beq S (nth R k).2.2))))

private theorem checkDD_split (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (i j : ℕ) (y z : DDCert) (P A S : ℕ) :
    checkDD n R ex (.split i j y z) P A S =
      ((Nat.blt i n && Nat.blt j n) &&
        (checkDD n R ex y (addPair n P i j) A S && checkDD n R ex z P (addPair n A i j) S)) := rfl

private theorem checkDD_sat (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (u : ℕ) (l : List ℕ) (c : DDCert) (P A S : ℕ) :
    checkDD n R ex (.sat u l c) P A S =
      ((Nat.blt u n && ((allLt n l && nodupB l) && (allNbr n P u l && Nat.beq (lenB l) (degOf ex u)))) &&
        checkDD n R ex c P A (Nat.lor S (Nat.shiftLeft 1 u))) := rfl

private theorem checkDD_cyc4 (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (a b c d P A S : ℕ) :
    checkDD n R ex (.cyc4 a b c d) P A S =
      (allLt n [a, b, c, d] &&
        (((pb n P a b && pb n P b c) && (pb n P c d && pb n P d a)) &&
          (!(Nat.beq a c) && !(Nat.beq b d)))) := rfl

private theorem checkDD_cyc8 (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (a b c d e f g h P A S : ℕ) :
    checkDD n R ex (.cyc8 a b c d e f g h) P A S =
      (allLt n [a, b, c, d, e, f, g, h] &&
        ((((pb n P a b && pb n P b c) && (pb n P c d && pb n P d e)) &&
            ((pb n P e f && pb n P f g) && (pb n P g h && pb n P h a))) &&
          nodupB [a, b, c, d, e, f, g, h])) := rfl

private theorem checkDD_cyc16 (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (l : List ℕ) (P A S : ℕ) :
    checkDD n R ex (.cyc16 l) P A S =
      (Nat.beq (lenB l) 16 && (allLt n l && (nodupB l && cycleEdgesB n P l))) := rfl

private theorem checkDD_deg (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (u : ℕ) (l : List ℕ) (P A S : ℕ) :
    checkDD n R ex (.deg u l) P A S =
      (Nat.blt u n &&
        (Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) 0 &&
          Nat.blt (lenB l) (degOf ex u))) := rfl

private theorem checkDD_hole (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (k P A S : ℕ) :
    checkDD n R ex (.hole k) P A S =
      (Nat.blt k (lenR R) &&
        (Nat.beq P (nth R k).1 && (Nat.beq A (nth R k).2.1 && Nat.beq S (nth R k).2.2))) := rfl

private theorem inv_sat_of_dd16 {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {ex : List (ℕ × ℕ)} (hC : IsDD16Completion ex H) {P A S : ℕ} (hI : Inv H P A S)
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

/-- **Soundness of `checkDD`.** Any `DDCert` passing `checkDD` refutes `(P, A, S)` for all
`{C₄, C₈, C₁₆}`-free graphs on `Fin n` with degree profile `degOf ex`. -/
theorem checkDD_sound {n : ℕ} {R : List (ℕ × ℕ × ℕ)} {ex : List (ℕ × ℕ)}
    (hR : ∀ st ∈ R, RefutedDD16 n ex st) :
    ∀ (c : DDCert) (P A S : ℕ), checkDD n R ex c P A S = true →
      RefutedDD16 n ex (P, A, S) := by
  intro c
  induction c with
  | split i j y z ihy ihz =>
    intro P A S hc H _ hC hI
    rw [checkDD_split] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨hi, hj⟩, hy, hz⟩ := hc
    by_cases hij : H.Adj ⟨i, hi⟩ ⟨j, hj⟩
    · exact ihy _ _ _ hy H hC (hI.addPair_pos hij)
    · exact ihz _ _ _ hz H hC (hI.addPair_neg hij)
  | sat u l c ih =>
    intro P A S hc H _ hC hI
    rw [checkDD_sat] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, allLt_iff, nodupB_iff, allNbr_iff,
      Nat.beq_eq, lenB_eq] at hc
    obtain ⟨⟨hu, ⟨hlt, hnd⟩, hnb, hlen⟩, hnext⟩ := hc
    exact ih _ _ _ hnext H hC (inv_sat_of_dd16 (u := ⟨u, hu⟩) hC hI hlt hnd hnb hlen)
  | cyc4 a b c d =>
    intro P A S hc H _ hC hI
    rw [checkDD_cyc4] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Bool.not_eq_true', beq_false_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd⟩, ⟨⟨hab, hbc⟩, hcd, hda⟩, hac, hbd⟩ := hc
    refine hC.no4 (hasCycleOfLength_four (a := (⟨a, ha⟩ : Fin n)) (b := ⟨b, hb⟩)
      (c := ⟨c, hc'⟩) (d := ⟨d, hd⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd)
      (hI.pos _ _ hda) ?_ ?_)
    · exact fun e => hac (Fin.val_eq_of_eq e)
    · exact fun e => hbd (Fin.val_eq_of_eq e)
  | cyc8 a b c d e f g h =>
    intro P A S hc H _ hC hI
    rw [checkDD_cyc8] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, nodupB_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd, he, hf, hg, hh⟩, ⟨⟨⟨hab, hbc⟩, hcd, hde⟩, ⟨hef, hfg⟩, hgh, hha⟩,
      hnd⟩ := hc
    refine hC.no8 (hasCycleOfLength_eight (v₀ := (⟨a, ha⟩ : Fin n)) (v₁ := ⟨b, hb⟩)
      (v₂ := ⟨c, hc'⟩) (v₃ := ⟨d, hd⟩) (v₄ := ⟨e, he⟩) (v₅ := ⟨f, hf⟩) (v₆ := ⟨g, hg⟩)
      (v₇ := ⟨h, hh⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd) (hI.pos _ _ hde)
      (hI.pos _ _ hef) (hI.pos _ _ hfg) (hI.pos _ _ hgh) (hI.pos _ _ hha) ?_)
    exact List.Nodup.of_map Fin.val hnd
  | cyc16 l =>
    intro P A S hc H _ hC hI
    rw [checkDD_cyc16] at hc
    simp only [Bool.and_eq_true, Nat.beq_eq, lenB_eq, allLt_iff, nodupB_iff] at hc
    obtain ⟨hlen, hlt, hnd, hce⟩ := hc
    have hcyc := hasCycleOfLength_of_cycleEdgesB hI (by omega) hlt hnd hce
    rw [hlen] at hcyc
    exact hC.no16 hcyc
  | deg u l =>
    intro P A S hc H _ hC hI
    rw [checkDD_deg] at hc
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
  | hole k =>
    intro P A S hc
    rw [checkDD_hole] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, lenR_eq] at hc
    obtain ⟨hk, h1, h2, h3⟩ := hc
    have hmem := nth_mem R k hk
    have : ((P, A, S) : ℕ × ℕ × ℕ) = nth R k := by rw [h1, h2, h3]
    rw [this]
    exact hR _ hmem

/-- **Graph refutation from a `{C₄, C₈, C₁₆}`-free certificate.** -/
theorem false_of_dd16Init {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {ex : List (ℕ × ℕ)} {E NonE : List (ℕ × ℕ)}
    (e : Fin n ≃ V)
    (hdeg : ∀ i : Fin n, G.degree (e i) = degOf ex i)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (no16 : ¬HasCycleOfLength G 16)
    (hEr : ∀ p ∈ E, p.1 < n ∧ p.2 < n) (hNr : ∀ p ∈ NonE, p.1 < n ∧ p.2 < n)
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < n) (h2 : p.2 < n), G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (hN : ∀ p ∈ NonE, ∀ (h1 : p.1 < n) (h2 : p.2 < n), ¬G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (href : RefutedDD16 n ex (ddInit n E NonE)) : False := by
  let H : SimpleGraph (Fin n) := G.comap e
  let iso : H ≃g G := comapIso G e
  have hC : IsDD16Completion ex H :=
    { degree i := by rw [← iso.degree_eq i]; exact hdeg i
      no4 h := no4 ((hasCycleOfLength_iff_of_iso iso).mp h)
      no8 h := no8 ((hasCycleOfLength_iff_of_iso iso).mp h)
      no16 h := no16 ((hasCycleOfLength_iff_of_iso iso).mp h) }
  exact href H hC (ddInit_inv hEr hNr hE hN)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
