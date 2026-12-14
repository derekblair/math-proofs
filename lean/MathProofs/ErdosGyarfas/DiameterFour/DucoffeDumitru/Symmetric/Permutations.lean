import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.State

/-!
# Checking simultaneous vertex swaps

A branch may use a different permutation for each alternative. The certificate
gives a list of transpositions. Only their endpoints need row checks, because
both pair masks are symmetric and every other label stays fixed.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric

open SimpleGraph Completion

abbrev Swaps := List (ℕ × ℕ)

private def move (a b i : ℕ) : ℕ :=
  cond (Nat.beq i a) b (cond (Nat.beq i b) a i)

private def exchange (a b r : ℕ) : ℕ :=
  cond (tb r a == tb r b) r
    (Nat.xor r (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)))

noncomputable def relabel (s : Swaps) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ f i => f (move p.1 p.2 i)) s

private noncomputable def pull (s : Swaps) (r : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) r (fun p _ m => exchange p.1 p.2 m) s

private theorem tb_exchange (a b r i : ℕ) : tb (exchange a b r) i = tb r (move a b i) := by
  unfold exchange move
  by_cases ha : i = a
  · subst i
    by_cases he : tb r a = tb r b
    · simp [he]
    simp only [show (tb r a == tb r b) = false from beq_eq_false_iff_ne.mpr he,
      Bool.cond_false, tb_xor, tb_lor, tb_one_shiftLeft]
    cases h : tb r a <;> cases h' : tb r b <;> simp_all
  by_cases hb : i = b
  · subst i
    by_cases he : tb r a = tb r b
    · simp [he, ha]
    simp only [show (tb r a == tb r b) = false from beq_eq_false_iff_ne.mpr he,
      Bool.cond_false, tb_xor, tb_lor, tb_one_shiftLeft]
    cases h : tb r a <;> cases h' : tb r b <;> simp_all
  have ea : Nat.beq i a = false := Completion.beq_false_iff.mpr ha
  have eb : Nat.beq i b = false := Completion.beq_false_iff.mpr hb
  rw [ea, eb, Bool.cond_false, Bool.cond_false]
  cases (tb r a == tb r b)
  · rw [Bool.cond_false, tb_xor, tb_lor, tb_one_shiftLeft, tb_one_shiftLeft]
    simp [Ne.symm ha, Ne.symm hb]
  · rfl

private theorem tb_pull (s : Swaps) (r i : ℕ) : tb (pull s r) i = tb r (relabel s i) := by
  induction s generalizing i with
  | nil => rfl
  | cons p s ih =>
    change tb (exchange p.1 p.2 (pull s r)) i = tb r (relabel s (move p.1 p.2 i))
    rw [tb_exchange, ih]

variable {n D P A S : ℕ} {s : Swaps} {G : SimpleGraph (Fin n)}

private def Touched (s : Swaps) (i : ℕ) : Prop := ∃ p ∈ s, i = p.1 ∨ i = p.2

private theorem fixed {i : ℕ} (h : ¬Touched s i) : relabel s i = i := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have ha : Nat.beq i p.1 = false := by
      exact Completion.beq_false_iff.mpr (show i ≠ p.1 from fun e => h ⟨p, List.mem_cons_self .., Or.inl e⟩)
    have hb : Nat.beq i p.2 = false := by
      exact Completion.beq_false_iff.mpr (show i ≠ p.2 from fun e => h ⟨p, List.mem_cons_self .., Or.inr e⟩)
    change relabel s (move p.1 p.2 i) = i
    rw [move, ha, hb, Bool.cond_false, Bool.cond_false]
    apply ih
    rintro ⟨q,hq,he⟩
    exact h ⟨q,List.mem_cons_of_mem _ hq,he⟩

private theorem perm_of_bounds (h : ∀ i, Touched s i → i < n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (e i).val = relabel s i := by
  induction s with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons p s ih =>
    let a : Fin n := ⟨p.1,h _ ⟨p,List.mem_cons_self ..,Or.inl rfl⟩⟩
    let b : Fin n := ⟨p.2,h _ ⟨p,List.mem_cons_self ..,Or.inr rfl⟩⟩
    obtain ⟨e,he⟩ := ih (by
      rintro i ⟨q,hq,hi⟩
      exact h i ⟨q,List.mem_cons_of_mem _ hq,hi⟩)
    refine ⟨(Equiv.swap a b).trans e, fun i => ?_⟩
    change (e (Equiv.swap a b i)).val = relabel s (move a b i)
    rw [he]
    congr 1
    by_cases ha : i = a
    · subst i; simp [move]
    have ha' : Nat.beq i a = false := Completion.beq_false_iff.mpr (show i.val ≠ a.val from ha ∘ Fin.ext)
    by_cases hb : i = b
    · subst i; rw [Equiv.swap_apply_right, move, ha', Bool.cond_false]; simp
    have hb' : Nat.beq i b = false := Completion.beq_false_iff.mpr (show i.val ≠ b.val from hb ∘ Fin.ext)
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, move, ha', hb']; rfl

private noncomputable def checkRow (n D P A S : ℕ) (s : Swaps) (i : ℕ) : Bool :=
  let j := relabel s i
  Nat.blt i n && Nat.beq (cap D i) (cap D j) && (tb S i == tb S j) &&
    Nat.beq (row n P i) (pull s (row n P j)) && Nat.beq (row n A i) (pull s (row n A j))

noncomputable def preserves (n D P A S : ℕ) (s : Swaps) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ b => checkRow n D P A S s p.1 && checkRow n D P A S s p.2 && b) s

private theorem checked {i : ℕ} (h : preserves n D P A S s = true) (hi : Touched s i) :
    checkRow n D P A S s i = true := by
  let f := checkRow n D P A S s
  suffices ∀ l : Swaps, List.rec (motive := fun _ => Bool) true
      (fun p _ b => f p.1 && f p.2 && b) l = true → Touched l i → f i = true from
    this s h hi
  intro l
  induction l with
  | nil => simp [Touched]
  | cons p l ih =>
    intro hc ht
    simp only [Bool.and_eq_true] at hc
    obtain ⟨q,hq,he⟩ := ht
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases he with rfl | rfl
      · exact hc.1.1
      · exact hc.1.2
    · exact ih hc.2 ⟨q,hq,he⟩

private theorem pair_invariant {M : ℕ} (e : Equiv.Perm (Fin n))
    (he : ∀ i, (e i).val = relabel s i) (hs : SymmetricMask n M)
    (hr : ∀ i : Fin n, Touched s i → row n M i = pull s (row n M (relabel s i)))
    (i j : Fin n) : pb n M i j = pb n M (e i) (e j) := by
  have f (a b : Fin n) (ha : Touched s a) : pb n M a b = pb n M (e a) (e b) := by
    rw [← tb_row M _ b.isLt, ← tb_row M _ (e b).isLt, hr a ha, tb_pull, he a, he b]
  by_cases hi : Touched s i
  · exact f i j hi
  by_cases hj : Touched s j
  · have sym (a b : Fin n) : pb n M a b = pb n M b a :=
      Bool.eq_iff_iff.mpr ⟨hs a b, hs b a⟩
    rw [sym i j, f j i hj, sym (e j) (e i)]
  rw [he, he, fixed hi, fixed hj]

/-- Relabel just the two edge masks and the saturation invariant. Returning
the permutation lets callers transport any graph property preserved by isomorphism. -/
theorem permuted_state (hI : Inv G P A S) (hA : SymmetricMask n A)
    {u v w : Fin n} (h : preserves n D P A S s = true)
    (hu : relabel s u = u) (hv : relabel s v = w) (huw : G.Adj u w) :
    ∃ e : Equiv.Perm (Fin n), (∀ i : Fin n, cap D i = cap D (e i)) ∧
      Inv (G.comap e) (addPair n P u v) A S := by
  have hc (i : ℕ) (hi : Touched s i) := checked h hi
  simp only [checkRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at hc
  obtain ⟨e,he⟩ := perm_of_bounds (n := n) (s := s) (fun i hi => (hc i hi).1.1.1.1)
  have hp := pair_invariant e he hI.symm (fun i hi => (hc i hi).1.2)
  have ha := pair_invariant e he hA (fun i hi => (hc i hi).2)
  have eq (i : Fin n) : cap D i = cap D (e i) ∧ tb S i = tb S (e i) := by
    rw [he]
    by_cases hi : Touched s i
    · exact ⟨(hc i hi).1.1.1.2,(hc i hi).1.1.2⟩
    · rw [fixed hi]; exact ⟨rfl,rfl⟩
  let H := G.comap e
  have hJ : Inv H P A S := by
    refine ⟨fun a b hab => hI.pos (e a) (e b) ((hp a b) ▸ hab),
      fun a b hab => hI.neg (e a) (e b) ((ha a b) ▸ hab), hI.symm, ?_⟩
    intro a b hsa hab
    rw [hp]
    exact hI.sat _ _ ((eq a).2 ▸ hsa) hab
  have hadj : H.Adj u v := by
    change G.Adj (e u) (e v)
    rwa [show e u = u from Fin.ext ((he u).trans hu), show e v = w from Fin.ext ((he v).trans hv)]
  exact ⟨e, fun i => (eq i).1, hJ.addPair_pos hadj⟩

/-- It suffices to refute completions isomorphic to the given graph. This form
also transports additional hypotheses such as a bound on distances. -/
theorem exclude_permutation_of_iso [DecidableRel G.Adj] (hG : Candidate D G) (hI : Inv G P A S)
    (hA : SymmetricMask n A) {u v w : Fin n} (h : preserves n D P A S s = true)
    (hu : relabel s u = u) (hv : relabel s v = w)
    (hy : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], Candidate D H →
      Inv H (addPair n P u v) A S → (H ≃g G) → False) : ¬G.Adj u w := by
  intro huw
  obtain ⟨e,eq,hJ⟩ := permuted_state (u := u) (v := v) hI hA h hu hv huw
  let H := G.comap e
  let iso : H ≃g G := comapIso G e
  have hH : Candidate D H := by
    refine ⟨fun a b hab => ?_, fun a => ?_, ?_⟩
    · rw [← iso.degree_eq]
      exact hG.lower _ _ (iso.map_rel_iff.mpr hab)
    · rw [← iso.degree_eq, eq a]
      exact hG.upper _
    · exact fun h => hG.avoids ((hasDyadicCycle_iff_of_iso iso).mp h)
  exact hy H hH hJ iso

/-- A permuted completion would contradict the positive child for the representative. -/
theorem exclude_permutation [DecidableRel G.Adj] (hG : Candidate D G) (hI : Inv G P A S)
    (hA : SymmetricMask n A) {u v w : Fin n} (h : preserves n D P A S s = true)
    (hu : relabel s u = u) (hv : relabel s v = w)
    (hy : Refuted n D (addPair n P u v, A, S)) : ¬G.Adj u w := by
  exact exclude_permutation_of_iso hG hI hA h hu hv fun H _ hH hJ _ => hy H hH hJ hA

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric
