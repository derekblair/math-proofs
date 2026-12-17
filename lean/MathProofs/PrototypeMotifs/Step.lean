import MathProofs.PrototypeMotifs.Buckets

namespace PrototypeMotifs
open Finset
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {A : Fields V} {n w k m : ℕ}

def branches (w k : ℕ) := (k+1) * (4*w+1)^k

def nextBound (N m k : ℕ) := (N+1) * m^(k+1)

theorem next_ge (N : ℕ) (h : 1 ≤ m) : m ≤ nextBound N m k :=
  (show m ≤ m^(k+1) from by simpa using Nat.pow_le_pow_right h (Nat.le_add_left 1 k)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem stable (r : ready A w) {t : Term V n} (p : Fits A m t) (h : m ≤ k) :
    Fits (grow A w) k t := by
  intro a ha
  have u := p a ha
  cases a with
  | fixed z => exact Nat.le_trans u h
  | localW i g => exact fun v => (u v).trans h
  | same i j f g => exact ⟨reads_grow r u.1,reads_grow r u.2⟩

theorem bin_bound (A : Fields V) (w : ℕ) (s : List (Tie V n)) (a : 0 < s.length)
    (f : V → ℤ) (b : ∀ x, (f x).natAbs ≤ m) (c : Code s.length w) (v : V) :
    (bin A w s a f c v).natAbs ≤ Fintype.card V * m := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ m (fun x _ => ?_)).trans ?_
  · split
    · exact b x
    · exact Nat.zero_le _
  · exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem wires_ok (r : ready A w) {s : List (Tie V n)} (e : Tied A s)
    (c : Code s.length w) : Fits (grow A w) m (wiring A w s c) := by
  intro a h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact ⟨fun v => mem_biUnion.mpr ⟨_,(e _ (List.get_mem _ c.1)).2 v,decode_mem r _ _⟩,
    reads_grow r (e _ (List.get_mem _ j)).2⟩

theorem emit_length (A : Fields V) (w : ℕ) (p : Parts V n) (s : p.ties.length ≤ k) :
    (emit A w p).length ≤ branches w k := by
  unfold emit branches
  split
  · simp only [Code,List.length_map,length_toList,card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fun]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) s)
  · simp only [List.length_cons,List.length_nil]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

theorem emit_ok (r : ready A w) (hm : 1 ≤ m) {p : Parts V n}
    (h : Detached A m k p) {l : ℕ} (kl : k ≤ l) {u} (a : u ∈ emit A w p) :
    u.length ≤ l+1 ∧ Fits (grow A w) (nextBound (Fintype.card V) m l) u := by
  have g := stable r h.rest (next_ge (k := l) (Fintype.card V) hm)
  have j : Fintype.card V * m^k ≤ nextBound (Fintype.card V) m l :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hm (by omega))
  have sz := h.size
  unfold emit at a
  split at a
  next b =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp a
    constructor
    · simp [compile,wiring]; omega
    · intro v hv
      rcases List.mem_append.mp hv with q|q
      · rcases List.mem_cons.mp q with rfl|q
        · exact fun _ => (bin_bound A w p.ties b _ h.weight c _).trans j
        · exact wires_ok r h.ties c _ q
      · exact g v q
  next b =>
    obtain rfl := List.mem_singleton.mp a
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|q
    · have z := (Int.natAbs_sum_le univ p.w).trans
        (sum_le_card_nsmul _ _ (m^k) (fun i _ => h.weight i))
      rw [card_univ] at z
      exact z.trans j
    · exact g v q

end
end PrototypeMotifs
