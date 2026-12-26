import Std.Tactic

namespace LocalCoorder

theorem lift_margins (b t p s l : Int) :
    (l * p + b) - (l * s + t) = l * (p - s) + (b - t) := by
  rw [Int.mul_sub]
  omega

theorem same_slice (b t p s l : Int) (h : p = s) :
    l * s + t ≤ l * p + b ↔ t ≤ b := by
  subst p
  omega

theorem positive_gap (b c p q l w : Int)
    (hw : 0 ≤ w) (hl : 2*w < l) (hp : p < q)
    (hb : -w ≤ b) (hc : c ≤ w) :
    l * p + c < l * q + b := by
  have hpq : 1 ≤ q-p := by omega
  have h1 : l * 1 ≤ l * (q-p) := Int.mul_le_mul_of_nonneg_left hpq (by omega)
  rw [Int.mul_one, Int.mul_sub] at h1
  omega

def bitGE (j p : Int) : Int := if j ≤ p then 1 else 0

theorem adjacent_flags (s p : Int) :
    bitGE s p - bitGE (s+1) p = if p = s then 1 else 0 := by
  unfold bitGE
  split <;> split <;> split <;> omega

theorem force_single_slice (s p u t m : Int) (hu : u - t < m) :
    t+m ≤ u + m * (bitGE s p - bitGE (s+1) p) ↔ p=s ∧ t≤u := by
  rw [adjacent_flags]
  by_cases h : p = s
  · simp only [h, ite_true, Int.mul_one, true_and]
    omega
  · simp only [h, ite_false, Int.mul_zero, Int.add_zero, false_and]
    exact ⟨fun hbad => False.elim ((Int.not_le_of_gt (by omega : u < t + m)) hbad), False.elim⟩

theorem off_slice_saturates (b t p s l w : Int)
    (hw : 0 ≤ w) (hl : 2*w < l)
    (hb0 : -w ≤ b) (hb1 : b ≤ w) (ht0 : -w ≤ t) (ht1 : t ≤ w)
    (hs : p ≠ s) :
    bitGE (l*s+t) (l*p+b) = bitGE s p := by
  rcases (show p < s ∨ s < p by omega) with hp | hp
  · have hh := positive_gap t b p s l w hw hl hp ht0 hb1
    simp [bitGE, Int.not_le_of_gt hh, Int.not_le_of_gt hp]
  · have hh := positive_gap b t s p l w hw hl hp hb0 ht1
    simp [bitGE, Int.le_of_lt hh, Int.le_of_lt hp]

#print axioms off_slice_saturates
#print axioms lift_margins
#print axioms same_slice
#print axioms positive_gap
#print axioms adjacent_flags
#print axioms force_single_slice

def countHits {α : Type} (xs : List α) (p : α → Bool) : Nat :=
  match xs with
  | [] => 0
  | a :: as => (if p a then 1 else 0) + countHits as p

theorem splitCountByKey {α : Type} (xs : List α) (key : α → Int)
    (accept : α → Bool) (S : List Int)
    (part : ∀ a, a ∈ xs → countHits S (fun s => s == key a) = 1) :
    (S.map (fun s => countHits xs (fun a => (s == key a) && accept a))).sum =
      countHits xs accept := by
  have hz : ∀ T : List Int, countHits T (fun _ => false) = 0 := by
    intro T
    induction T with
    | nil => rfl
    | cons q qs ih => simp [countHits, ih]
  have distribute : ∀ (T : List Int) (f g : Int → Nat),
      (T.map (fun q => f q + g q)).sum = (T.map f).sum + (T.map g).sum := by
    intro T f g
    induction T with
    | nil => rfl
    | cons q qs ih => simp [ih]; omega
  have convert : ∀ (T : List Int) (f : Int → Bool),
      (T.map (fun q => if f q then 1 else 0)).sum = countHits T f := by
    intro T f
    induction T with
    | nil => rfl
    | cons q qs ih => simp [countHits, ih]
  induction xs with
  | nil =>
    induction S with
    | nil => rfl
    | cons q qs ih => simpa [countHits] using ih (by simp)
  | cons a as ih =>
    have ra := part a (by simp)
    have tails := ih (fun b hb => part b (by simp [hb]))
    simp only [countHits]
    rw [distribute, convert, tails]
    cases ha : accept a
    · simp [hz]
    · simpa [ha] using congrArg (fun u => u + countHits as accept) ra

#print axioms splitCountByKey

end LocalCoorder
