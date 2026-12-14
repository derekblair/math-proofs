import MathProofs.SparseEditRootedTraces.Locality

/-! Search schedules. A visit is a vertex in a breadth-first layer (we
charge the full ball at every depth), or an occurrence in a dart frontier.
Sorting or indexing the emitted records is accounted for separately. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem edges_size {G : Graph V} {d : ℕ} (hs : Simple G) (hd : Bounded G d) :
    G.card ≤ Fintype.card V * d := by
  apply le_trans (card_le_card ?_) (darts_size hd)
  intro e he
  rw [dart_iff, canonical (hs e he)]
  exact he

def levels (G : Graph V) (r : ℕ) (x : V) :=
  ∑ k ∈ range (r+1), (ball G k x).card

def scan (G : Graph V) (s : ℕ) :=
  ∑ e ∈ G, (levels (G.erase e) ((s-1)/2) e.1 + levels (G.erase e) (s/2) e.2)

def breadth (D s : ℕ) := (D+1) * (2 * ((s/2+1) * volume D (s/2)))

theorem levels_bound {G : Graph V} {D r R : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (hr : r ≤ R) (x : V) : levels G r x ≤ (R+1)*volume D R := by
  apply (sum_le_card_nsmul _ _ (volume D R) ?_).trans
  · rw [card_range]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro k hk
    exact (card_le_card (ball_mono (by have := mem_range.mp hk; omega : k ≤ R))).trans
      (ball_size hd hg R x)

theorem scan_bound {G : Graph V} {D : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (hs : Simple G) (s : ℕ) : scan G s ≤ Fintype.card V * breadth D s := by
  rw [breadth, ← mul_assoc, two_mul]
  apply (sum_le_card_nsmul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (edges_size hs hg))
  intro e _
  have he := bounded_sub hg (erase_subset e G)
  exact Nat.add_le_add (levels_bound hd he (by omega) _) (levels_bound hd he le_rfl _)

def treeVisits (s : ℕ) : ℕ → Graph V → ℕ
  | 0, _ => 0
  | i+1, G => scan G s + ∑ e ∈ anchor G s, treeVisits s i (G.erase e)

theorem tree_bound {G : Graph V} {D s : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (hs : Simple G) (ht : 1 ≤ s) (i : ℕ) :
    treeVisits s i G ≤ Fintype.card V * (i * s^i * breadth D s) := by
  induction i generalizing G with
  | zero => simp [treeVisits]
  | succ i ih =>
    rw [treeVisits]
    have hsum : (∑ e ∈ anchor G s, treeVisits s i (G.erase e)) ≤
        s * (Fintype.card V * (i * s^i * breadth D s)) := by
      apply (sum_le_card_nsmul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (anchor_size G ht))
      exact fun e _ => ih (bounded_sub hg (erase_subset ..)) (fun f hf => hs f (mem_erase.mp hf).2)
    have he : scan G s ≤ s^(i+1) * (Fintype.card V * breadth D s) :=
      (scan_bound hd hg hs s).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos ht))
    exact (Nat.add_le_add he hsum).trans (le_of_eq (by ring))

def emissions (G : Graph V) (r : ℕ) (e : Dart V) :=
  ∑ k ∈ range (r+1), (front G k e).card

/-- Reuse all levels up to the largest half length. Charge an extra
traversal per requested length for grouping the two lists. -/
def modalVisits (G : Graph V) (a : ℕ) :=
  (a+1) * ∑ e ∈ darts G, (emissions G ((a+1)/2) e + emissions G ((a+1)/2) e.swap)

def modalFactor (D a : ℕ) := (a+1) * ((D+1) * (2 * (((a+1)/2+1) * D^((a+1)/2))))

theorem modal_bound {G : Graph V} {D : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1)) (a : ℕ) :
    modalVisits G a ≤ Fintype.card V * modalFactor D a := by
  let r := (a+1)/2
  have he (e : Dart V) : emissions G r e ≤ (r+1)*D^r := by
    apply (sum_le_card_nsmul _ _ (D^r) ?_).trans
    · rw [card_range]; exact le_rfl
    · intro k hk
      exact (front_size hg k e).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_lt_succ (mem_range.mp hk)))
  have h : (∑ e ∈ darts G, (emissions G r e + emissions G r e.swap)) ≤
      (Fintype.card V * (D+1)) * (2*((r+1)*D^r)) := by
    rw [two_mul]
    apply (sum_le_card_nsmul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (darts_size hg))
    exact fun e _ => Nat.add_le_add (he e) (he e.swap)
  apply (Nat.mul_le_mul_left (a+1) h).trans
  exact le_of_eq (by unfold modalFactor r; ring)

end
end SparseEdit
