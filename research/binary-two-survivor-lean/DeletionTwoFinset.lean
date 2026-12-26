import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

namespace DeletionTwo

def samples (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

abbrev Word (n : ℕ) := Fin n → Bool

def positions (w : Word n) (b : Bool) : Finset (Fin n) := Finset.univ.filter (fun i => w i = b)

theorem sample_card : (samples n).card = n.choose 2 := by
  simp [samples, Finset.card_powersetCard]

theorem sample_two (s : Finset (Fin n)) (hs : s ∈ samples n) : s.card = 2 :=
  (Finset.mem_powersetCard.mp hs).2

theorem sample_nonempty (s : Finset (Fin n)) (hs : s ∈ samples n) : s.Nonempty :=
  Finset.card_pos.mp (by rw [sample_two s hs]; decide)

def sampleWord (w : Word n) (s : ↥(samples n)) : Bool × Bool :=
  (w (s.1.min' (sample_nonempty s.1 s.2)), w (s.1.max' (sample_nonempty s.1 s.2)))

theorem sample_pair (s : ↥(samples n)) :
    ∀ i ∈ s.1, i = s.1.min' (sample_nonempty s.1 s.2) ∨
      i = s.1.max' (sample_nonempty s.1 s.2) := by
  rcases Finset.card_eq_two.mp (sample_two s.1 s.2) with ⟨a,b,hab,he⟩
  intro i hi
  have ha : a ∈ s.1 := by simp [he]
  have hb : b ∈ s.1 := by simp [he]
  have hi' : i = a ∨ i = b := by simpa [he] using hi
  let k := sample_nonempty s.1 s.2
  have hmin : s.1.min' k ∈ s.1 := Finset.min'_mem _ _
  have hmax : s.1.max' k ∈ s.1 := Finset.max'_mem _ _
  have hm' : s.1.min' k = a ∨ s.1.min' k = b := by simpa [he] using hmin
  have hM' : s.1.max' k = a ∨ s.1.max' k = b := by simpa [he] using hmax
  change i = s.1.min' k ∨ i = s.1.max' k
  rcases hm' with hm|hm <;> rcases hM' with hM|hM
  · exfalso
    have h1 : s.1.min' k ≤ b := Finset.min'_le s.1 b hb
    have h2 : b ≤ s.1.max' k := Finset.le_max' s.1 b hb
    rw [hm] at h1
    rw [hM] at h2
    exact hab (le_antisymm h1 h2)
  · rw [hm,hM]
    exact hi'
  · rw [hm,hM]
    exact hi'.symm
  · exfalso
    have h1 : s.1.min' k ≤ a := Finset.min'_le s.1 a ha
    have h2 : a ≤ s.1.max' k := Finset.le_max' s.1 a ha
    rw [hm] at h1
    rw [hM] at h2
    exact hab (le_antisymm h2 h1)

theorem sample_diagonal_iff (w : Word n) (s : ↥(samples n)) (b : Bool) :
    sampleWord w s = (b,b) ↔ s.1 ⊆ positions w b := by
  change (w (s.1.min' _) , w (s.1.max' _)) = (b,b) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · intro ⟨hx,hy⟩ i hi
    have he := sample_pair s i hi
    rcases he with e|e
    · simp [positions,e,hx]
    · simp [positions,e,hy]
  · intro h
    constructor
    · simpa [positions] using h (Finset.min'_mem s.1 (sample_nonempty s.1 s.2))
    · simpa [positions] using h (Finset.max'_mem s.1 (sample_nonempty s.1 s.2))

theorem sample_diag_count (w : Word n) (b : Bool) :
    ((samples n).filter (fun s => s ⊆ positions w b)).card =
      ((positions w b).card).choose 2 := by
  have he : (samples n).filter (fun s => s ⊆ positions w b) = (positions w b).powersetCard 2 := by
    ext s
    simp [samples, and_comm]
  rw [he, Finset.card_powersetCard]

theorem monotone_no_reverse (w : Word n) (hw : Monotone w) (s : ↥(samples n)) :
    sampleWord w s ≠ (true,false) := by
  intro h
  change (w (s.1.min' _) , w (s.1.max' _)) = (true,false) at h
  rw [Prod.mk.injEq] at h
  have hmo := hw (Finset.min'_le s.1 _ (Finset.max'_mem s.1 (sample_nonempty s.1 s.2)))
  rw [h.1,h.2] at hmo
  exact (by decide : ¬ true ≤ false) hmo

def rowCount (w : Word n) (b : Bool × Bool) : ℕ :=
  ((samples n).attach.filter (fun s => sampleWord w s = b)).card

theorem rowCount_diagonal (w : Word n) (b : Bool) :
    rowCount w (b,b) = ((positions w b).card).choose 2 := by
  unfold rowCount
  have h :
      ((samples n).attach.filter (fun s => sampleWord w s = (b,b))) =
        ((samples n).attach.filter (fun s : ↥(samples n) => s.1 ⊆ positions w b)) := by
    ext s
    simp [sample_diagonal_iff]
  rw [h, Finset.filter_attach (fun s : Finset (Fin n) => s ⊆ positions w b) (samples n),
    Finset.card_map, Finset.card_attach, sample_diag_count]

theorem rowCount_reverse_eq_zero (w : Word n) (hw : Monotone w) :
    rowCount w (true,false) = 0 := by
  unfold rowCount
  rw [Finset.filter_false_of_mem]
  · simp
  · exact fun s _ => monotone_no_reverse w hw s

theorem positions_card_sum (w : Word n) :
    (positions w false).card + (positions w true).card = n := by
  have hh : (fun i => ¬ w i = false) = (fun i : Fin n => w i = true) := by
    funext i
    cases w i <;> simp
  simpa [positions, hh] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => w i = false))

theorem choose_add_two (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hrs (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.add_comm]
    change ((a+1)+b).choose 2 = (a+1).choose 2 + b.choose 2 + (a+1)*b
    rw [show (a+1)+b = (a+b)+1 by omega, hrs (a+b), hrs a, ih, Nat.add_mul, Nat.one_mul]
    omega

#print axioms rowCount_diagonal
#print axioms rowCount_reverse_eq_zero
#print axioms positions_card_sum
#print axioms choose_add_two
#print axioms sample_card
#print axioms sample_diagonal_iff
#print axioms sample_diag_count
#print axioms monotone_no_reverse
end DeletionTwo
