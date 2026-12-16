import MathProofs.PolyspacePoset.Bijection

/-! Count each fibre of the cut, then sum over ideals. The two guards in
the bases avoid any recursive call with unchanged core size. -/

namespace PolyspacePoset

open Finset

/-- The rising product also works when there are no extras. -/
def combine (e q : ℕ) (left right : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range (k+1), ∑ r ∈ range (k-i+1),
    left i * ((e-i).choose (k-i-r) * (right r * (q+r).ascFactorial (k-i-r)))

theorem insertion_ratio {q : ℕ} (hq : 0 < q) (r j : ℕ) :
    (q+r).ascFactorial j = (q+r+j-1).factorial / (q+r-1).factorial :=
  Nat.ascFactorial_eq_div' _ _ (by omega)

variable {α : Type*} [DecidableEq α] [PartialOrder α]
variable {Q A L B : Finset α} {d : ℕ}

omit [DecidableEq α] in
theorem Family.empty (Q : Finset α) : Family Q ∅ :=
  ⟨by simp, by simp⟩

variable [DecidableLT α]

theorem left_family (f : Family Q A) (hl : L ⊆ Q) :
    Family L (early (Q \ L) A) :=
  f.restrict hl (early_sub _ _)

theorem right_family (f : Family Q A) (L : Finset α) :
    Family (Q \ L) (A \ early (Q \ L) A) :=
  f.restrict sdiff_subset sdiff_subset

private theorem fibre_card (f : Family Q A) (hl : Ideal Q L d) (hd : d < Q.card)
    (i r j : ℕ) :
    let R := Q \ L
    let E := early R A
    ∑ p ∈ words L E i, ∑ T ∈ (E \ p.toFinset).powersetCard j,
      (tails R (A \ E) r T).card =
    countRow L E i * ((E.card-i).choose j *
      (countRow R (A \ E) r * (R.card+r).ascFactorial j)) := by
  intro R E
  apply sum_const_nat
  intro p hp
  have hu := (mem_words.mp hp).card_unused (left_family f hl.sub)
  rw [← hu, ← card_powersetCard]
  apply sum_const_nat
  intro T ht
  obtain ⟨sub,hj⟩ := mem_powersetCard.mp ht
  have free := extras_free f (R := R) sdiff_subset (T := T)
    (fun _ hx => (mem_sdiff.mp (sub hx)).1)
  rw [tails_card (hl.rest hd) (late_pred R A) free, hj]

/-- Exact recurrence, valid at any cut leaving a nonempty right core. -/
theorem countRow_split (f : Family Q A) (hd : d < Q.card) (k : ℕ) :
    countRow Q A k = ∑ L ∈ ideals Q d,
      let R := Q \ L
      let E := early R A
      combine E.card R.card (countRow L E) (countRow R (A \ E)) k := by
  rw [← packets_card f hd]
  simp only [packets, card_sigma, combine]
  refine sum_congr rfl fun L hL => sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  exact fibre_card f (mem_ideals.mp hL) hd i r (k-i-r)

/- With one compulsory predecessor, removing it leaves any ordering
of a subset of the dependent optionals. -/
omit [DecidableLT α] in
theorem constrained_count {x : α} (f : Family {x} B)
    (hb : ∀ b ∈ B, ∃ y ∈ ({x} : Finset α), y < b) (r : ℕ) :
    countRow {x} B r = B.card.choose r * r.factorial := by
  rw [← countRow_emptyCore (f.restrict (empty_subset _) (Subset.refl B)) r]
  symm
  apply card_bij (fun w _ => x :: w)
  · intro w hw
    have h := mem_words.mp hw
    have bw (y) (hy : y ∈ w) : y ∈ B := (h.allowed y hy).resolve_left (notMem_empty _)
    apply mem_words.mpr
    refine ⟨good_cons.mpr ⟨?_,h.good⟩, by simp, ?_, ?_⟩
    · intro y hy
      exact ⟨fun e => f.apart y (bw y hy) (by simp [e]),
        f.maximal y (bw y hy) x (.inl (mem_singleton_self _))⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact .inl (mem_singleton_self _)
      · exact .inr (bw y h')
    · simp [h.size, Nat.add_comm]
  · intro u _ v _ e
    exact (List.cons.inj e).2
  · intro w hw
    have h := mem_words.mp hw
    obtain ⟨z,hz,t,rfl⟩ := first_core (singleton_nonempty _) hb h
    obtain rfl := mem_singleton.mp hz
    obtain ⟨cross,gt⟩ := good_cons.mp h.good
    refine ⟨t,mem_words.mpr ⟨gt, by simp, ?_, ?_⟩,rfl⟩
    · intro y hy
      exact .inr ((h.allowed y (List.mem_cons_of_mem _ hy)).resolve_left
        (fun e => (cross y hy).1 (mem_singleton.mp e).symm))
    · have len := h.size
      simp only [List.length_cons, card_singleton] at len
      simp only [card_empty]
      omega

/-- Empty-core vector. -/
def falling (a k : ℕ) : ℕ := a.choose k * k.factorial

/-- Split at zero for a singleton core. The prefix consists of free
labels, and the stripped suffix begins with the sole core label. -/
def singletonRow (Q A : Finset α) : ℕ → ℕ :=
  let E := early Q A
  combine E.card 1 (falling E.card) (falling (A \ E).card)

theorem countRow_one (f : Family Q A) (hq : Q.card = 1) (k : ℕ) :
    countRow Q A k = singletonRow Q A k := by
  have iz : ideals Q 0 = {∅} := by
    ext L
    rw [mem_ideals, mem_singleton]
    exact ⟨fun h => card_eq_zero.mp h.size,
      fun e => e.symm ▸ ⟨empty_subset _,card_empty,by simp⟩⟩
  rw [countRow_split f (d := 0) (by omega), iz, sum_singleton]
  simp only [sdiff_empty, singletonRow, hq]
  obtain ⟨x,rfl⟩ := card_eq_one.mp hq
  have hf := f.restrict (empty_subset _) (early_sub {x} A)
  have hb := f.restrict (Subset.refl _) (sdiff_subset (t := early {x} A))
  rw [funext (countRow_emptyCore hf), funext (constrained_count hb (late_pred _ _))]
  rfl

end PolyspacePoset
