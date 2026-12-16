import MathProofs.PolyspacePoset.StreamCost

/-! Magnitudes in the volume computation. The signed bound uses the
sum of absolute values, hence also applies to unfinished outer sums.
No cancellation between positive and negative terms is needed. -/

namespace PolyspacePoset.Volume

open Finset
variable {α : Type} [DecidableEq α]

theorem path_magnitude (n : ℕ) (t : Form α) (S : Finset α) (w : List α) :
    path (transition n t) S w ≤ n.factorial^w.length := by
  induction w generalizing S with
  | nil => simp [path]
  | cons x xs ih =>
    rw [path,List.length_cons,pow_succ']
    apply Nat.mul_le_mul _ (ih _)
    unfold transition
    split
    · exact Nat.div_le_self ..
    · exact Nat.zero_le _

variable [PartialOrder α]

theorem interval_magnitude (n : ℕ) (t : Form α) (S H : Finset α) :
    interval (transition n t) S H ≤ H.card.factorial*n.factorial^H.card := by
  have sub : extensions H ⊆ arrangements H := fun _ h =>
    mem_arrangements.mpr ⟨(mem_extensions.mp h).1,(mem_extensions.mp h).2.1⟩
  have h := card_le_card sub
  rw [card_arrangements] at h
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  have l := sum_le_sum (s := extensions H) (f := path (transition n t) S)
    (g := fun _ => n.factorial^H.card) (fun w hw => by
      simpa only [extension_length hw] using path_magnitude n t S w)
  simpa only [interval,sum_const,smul_eq_mul] using l

omit [DecidableEq α] [PartialOrder α] in
theorem abs_map {β : Type} (xs : List β) (f : β → ℤ) {k : ℕ}
    (h : ∀ x ∈ xs, (f x).natAbs ≤ k) : (xs.map f).sum.natAbs ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h _ List.mem_cons_self)
      (ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))))

variable [DecidableLT α]

omit [DecidableEq α] in
theorem coefficient_bound {H : Finset α} {c : Component α} {u : Form α}
    (h : u ∈ alternatives H c) : u.coeff.natAbs ≤ 2 := by
  cases c <;> simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl <;> dsimp only <;> decide
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

theorem stream_magnitude {xs : List α} (hn : xs.Nodup) {H : Finset α}
    (hh : H ⊆ xs.toFinset) (n : ℕ) (cs : List (Component α)) (t : Form α) :
    (stream xs H n cs t).natAbs ≤
      t.coeff.natAbs * 12^cs.length * (H.card.factorial*n.factorial^H.card) := by
  induction cs generalizing t with
  | nil =>
    rw [stream,termValue,paths_correct hn _ hh _ le_rfl,List.length_nil,pow_zero,Nat.mul_one]
    split
    · rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (interval_magnitude ..)
    · exact Nat.zero_le _
  | cons c cs ih =>
    have a : (alternatives H c).length ≤ 6 := by cases c <;> simp [alternatives]
    rw [stream]
    apply le_trans (abs_map _ _ (k := t.coeff.natAbs * 2 * 12^cs.length *
      (H.card.factorial*n.factorial^H.card)) (fun u hu => ?_))
    · apply le_trans (Nat.mul_le_mul_right _ a)
      rw [List.length_cons,pow_succ]
      exact le_of_eq (by ring)
    · apply (ih _).trans
      simp only [product,Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (coefficient_bound hu)))

theorem numerator_bits {xs : List α} (hn : xs.Nodup) {H : Finset α}
    (hh : H ⊆ xs.toFinset) {n : ℕ} (size : H.card ≤ n) {cs : List (Component α)}
    (hc : cs.length ≤ n) :
    ((n.factorial : ℤ) * stream xs H n cs initial).natAbs <
      2^(4*n + (n+n*n+1)*(n+2) + 1) := by
  have e := stream_magnitude hn hh n cs initial
  have f : n.factorial ≤ 2^(n+n*n+1) :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^n)).trans (count_bits n).le
  have d := (Nat.factorial_le size).trans f
  have p : 12^cs.length ≤ (2^4)^n :=
    (Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) _).trans
      (Nat.pow_le_pow_right (by decide) hc)
  have r : n.factorial^H.card ≤ (2^(n+n*n+1))^n :=
    (Nat.pow_le_pow_left f _).trans (Nat.pow_le_pow_right (by positivity) size)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have b : (initial (α := α)).coeff.natAbs = 1 := rfl
  rw [b,one_mul] at e
  have u := Nat.mul_le_mul f (e.trans (Nat.mul_le_mul p (Nat.mul_le_mul d r)))
  apply lt_of_le_of_lt u
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_add,Nat.mul_two]
  omega

end PolyspacePoset.Volume
