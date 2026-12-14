import MathProofs.Erdos366.Fast
import MathProofs.Erdos366.Normal

/-!
# Finite search in the three canonical coordinates

The binary scan visits an initial interval determined by a monotone
height cutoff. Splitting the first coordinate into intervals keeps the
individual proof terms small. The cutoff for the other two coordinates
uses the smallest possible value of the first in each interval.
-/

namespace Erdos366

/-- Visit the first element unconditionally. Prune the right subtree
when its first element exceeds the bound. -/
def scan (keep test : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => test i
  | k+1 => scan keep test i k &&
      (let mid := Nat.add i (Nat.pow 2 k)
       !keep mid || scan keep test mid k)

theorem scan_iff {keep test : ℕ → Bool}
    (h : ∀ i j, i ≤ j → keep j = true → keep i = true)
    {i : ℕ} (hi : keep i = true) (k : ℕ) :
    scan keep test i k = true ↔
      ∀ j, i ≤ j → j < i + 2 ^ k → keep j = true → test j = true := by
  induction k generalizing i with
  | zero =>
    rw [scan, pow_zero]
    exact ⟨fun ht j h₁ h₂ _ => (show j = i by omega).symm ▸ ht,
      fun ht => ht i le_rfl (by omega) hi⟩
  | succ k ih =>
    rw [scan, Bool.and_eq_true_iff, ih hi, pow_succ]
    simp only [Nat.add_eq, Nat.pow_eq, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hl,hr⟩ j h₁ h₂ hj
      by_cases hj' : j < i + 2 ^ k
      · exact hl j h₁ hj' hj
      have hm := h _ _ (le_of_not_gt hj') hj
      exact (ih hm).mp (hr.resolve_left (by simp [hm])) j (by omega) (by omega) hj
    · intro ht
      refine ⟨fun j h₁ h₂ => ht j h₁ (by omega), ?_⟩
      cases hm : keep (i + 2 ^ k) with
      | false => exact .inl rfl
      | true => exact .inr ((ih hm).mpr fun j h₁ h₂ => ht j (by omega) (by omega))

def inside (d A X i : ℕ) : Bool := Nat.ble (Nat.mul A (Nat.pow i d)) X

theorem inside_iff {d A X i : ℕ} : inside d A X i = true ↔ A * i ^ d ≤ X := by
  simp only [inside, Nat.ble_eq, Nat.mul_eq, Nat.pow_eq]

theorem inside_mono (d A X : ℕ) (i j : ℕ) (h : i ≤ j) :
    inside d A X j = true → inside d A X i = true := by
  rw [inside_iff, inside_iff]
  exact fun hh => (Nat.mul_le_mul_left A (Nat.pow_le_pow_left h d)).trans hh

/-- The range has room for every positive coordinate below its height cutoff. -/
theorem scan_inside {test : ℕ → Bool} {i d A X k : ℕ} (ha : 0 < A)
    (hi : A * i ^ d ≤ X) (hi' : 0 < i) (hd : 3 ≤ d) (hx : X < (2 ^ k) ^ 3) :
    scan (inside d A X) test i k = true ↔
      ∀ j, i ≤ j → A * j ^ d ≤ X → test j = true := by
  rw [scan_iff (inside_mono d A X) (inside_iff.mpr hi)]
  simp only [inside_iff]
  refine ⟨fun h j hj hj' => h j hj ?_ hj', fun h j hj _ => h j hj⟩
  have hlow := (Nat.pow_le_pow_right (hi'.trans_le hj) hd).trans
    ((Nat.le_mul_of_pos_left _ ha).trans hj')
  have := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hlow.trans_lt hx)
  omega

/-- The mathematical property of one half-open interval in the cube coordinate. -/
def Clear (X lo hi : ℕ) : Prop :=
  ∀ c, 1 ≤ c → Squarefree c → ∀ b, 1 ≤ b → Squarefree b → Nat.Coprime b c →
  ∀ a, lo ≤ a → a < hi → c ^ 5 * b ^ 4 * a ^ 3 ≤ X →
    1 < c ^ 5 * b ^ 4 * a ^ 3 → ¬ Full 2 (c ^ 5 * b ^ 4 * a ^ 3 - 1)

theorem Clear.join {X lo mid hi : ℕ} (l : Clear X lo mid) (r : Clear X mid hi) :
    Clear X lo hi := by
  intro c hc sc b hb sb hbc a ha ha'
  rcases lt_or_ge a mid with ham | ham
  · exact l c hc sc b hb sb hbc a ha ham
  · exact r c hc sc b hb sb hbc a ham ha'

def clearAt (root : ℕ → Bool) (P A a : ℕ) : Bool :=
  let n := Nat.sub (Nat.mul A (Nat.pow a 3)) 1
  Nat.beq n 0 || !accepts root P n

def cubeBand (root : ℕ → Bool) (P A X lo hi k : ℕ) : Bool :=
  scan (fun a => Nat.ble (a+1) hi && inside 3 A X a) (clearAt root P A) lo k

def band (root : ℕ → Bool) (P Q X lo hi k : ℕ) : Bool :=
  (scan (inside 5 (lo ^ 3) X) (fun c =>
    !(Nat.beq (Q % c) 0) ||
    scan (inside 4 (lo ^ 3 * c ^ 5) X) (fun b =>
      !(Nat.beq (Q % b) 0 && Nat.beq (b.gcd c) 1) ||
      cubeBand root P (c ^ 5 * b ^ 4) X lo hi k) 1 k) 1 k)

variable {root : ℕ → Bool} {B D X lo hi k : ℕ}

/-- The numerical bounds needed for one slab of the sweep. -/
structure Bounds (B D X lo hi k : ℕ) : Prop where
  pos : 1 ≤ lo
  ord : lo < hi
  start : lo ^ 3 ≤ X
  width : hi ≤ lo + 2 ^ k
  depth : X < (2 ^ k) ^ 3
  table : X < (D + 1) ^ 4
  cutoff : X ≤ B ^ 5
  bound : X ≤ 10 ^ 27

theorem cubeBand_iff
    (hr : ∀ q, q ≤ 10 ^ 27 → (root q = true ↔ IsSquare q ∨ ∃ x : ℕ, q = x ^ 3))
    (h : Bounds B D X lo hi k) {A : ℕ} (ha : A * lo ^ 3 ≤ X) :
    cubeBand root (primorial B) A X lo hi k = true ↔
    ∀ a, lo ≤ a → a < hi → A * a ^ 3 ≤ X → 1 < A * a ^ 3 → ¬ Full 2 (A * a ^ 3 - 1) := by
  let keep := fun a => Nat.ble (a+1) hi && inside 3 A X a
  have keep_iff (a : ℕ) : keep a = true ↔ a < hi ∧ A * a ^ 3 ≤ X := by
    simp only [keep, Bool.and_eq_true_iff, Nat.ble_eq, inside_iff]; rfl
  have hmono (i j) (hij : i ≤ j) : keep j = true → keep i = true := by
    rw [keep_iff, keep_iff]
    exact fun hj => ⟨hij.trans_lt hj.1, (Nat.mul_le_mul_left A
      (Nat.pow_le_pow_left hij _)).trans hj.2⟩
  rw [cubeBand, scan_iff hmono ((keep_iff lo).mpr ⟨h.ord, ha⟩)]
  simp only [keep_iff]
  have spec (a : ℕ) (hh : A * a ^ 3 ≤ X) :
      clearAt root (primorial B) A a = true ↔
        (1 < A * a ^ 3 → ¬ Full 2 (A * a ^ 3 - 1)) := by
    simp only [clearAt, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Bool.or_eq_true, Nat.beq_eq,
      Bool.not_eq_true', ← Bool.not_eq_true]
    by_cases ht : 1 < A * a ^ 3
    · have hp : 0 < A * a ^ 3 - 1 := by omega
      rw [accepts_iff hr hp ((Nat.sub_le _ _).trans (hh.trans h.bound))
        ((Nat.sub_le _ _).trans (hh.trans h.cutoff))]
      simp [ht, hp.ne']
    · simp [ht, show A * a ^ 3 - 1 = 0 by omega]
  exact ⟨fun ht a h₁ h₂ h₃ => (spec a h₃).mp
    (ht a h₁ (h₂.trans_le h.width) ⟨h₂, h₃⟩),
    fun ht a h₁ _ h₂ => (spec a h₂.2).mpr (ht a h₁ h₂.1 h₂.2)⟩

private theorem guard_iff (a b : Bool) :
    (!a || b) = true ↔ (a = true → b = true) := by cases a <;> simp

private theorem within {c : ℕ} (h : Bounds B D X lo hi k) (hc : c ^ 4 ≤ X) : c ≤ D := by
  have := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (hc.trans_lt h.table)
  omega

theorem band_iff
    (hr : ∀ q, q ≤ 10 ^ 27 → (root q = true ↔ IsSquare q ∨ ∃ x : ℕ, q = x ^ 3))
    (h : Bounds B D X lo hi k) :
    band root (primorial B) (primorial D) X lo hi k = true ↔ Clear X lo hi := by
  have hpos : 0 < lo ^ 3 := Nat.pow_pos h.pos
  rw [band, scan_inside hpos (by simpa using h.start) (by decide) (by decide) h.depth]
  have hbScan (c : ℕ) (hc : 1 ≤ c) (h₁ : lo ^ 3 * c ^ 5 ≤ X) :
      (Nat.beq (primorial D % c) 0 = true) ↔ Squarefree c := by
    have hd := within h ((Nat.pow_le_pow_right hc (by decide : 4 ≤ 5)).trans
      ((Nat.le_mul_of_pos_left _ hpos).trans h₁))
    rw [Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero, squarefree_iff_dvd hd]
  have hstep (c : ℕ) (hc : 1 ≤ c) (h₁ : lo ^ 3 * c ^ 5 ≤ X) :
      (!Nat.beq (primorial D % c) 0 ||
        scan (inside 4 (lo ^ 3 * c ^ 5) X) (fun b =>
          !(Nat.beq (primorial D % b) 0 && Nat.beq (b.gcd c) 1) ||
          cubeBand root (primorial B) (c ^ 5 * b ^ 4) X lo hi k) 1 k) = true ↔
      (Squarefree c → ∀ b, 1 ≤ b → lo ^ 3 * c ^ 5 * b ^ 4 ≤ X →
        Squarefree b → Nat.Coprime b c →
        ∀ a, lo ≤ a → a < hi → c ^ 5 * b ^ 4 * a ^ 3 ≤ X →
          1 < c ^ 5 * b ^ 4 * a ^ 3 → ¬ Full 2 (c ^ 5 * b ^ 4 * a ^ 3 - 1)) := by
    have hp := Nat.mul_pos hpos (Nat.pow_pos (n := 5) hc)
    rw [guard_iff, hbScan c hc h₁, scan_inside hp (by simpa using h₁) (by decide) (by decide) h.depth]
    apply forall_congr'
    intro _
    apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    apply forall_congr'
    intro h₂
    have hd := within h ((Nat.le_mul_of_pos_left _ hp).trans h₂)
    have hA : c ^ 5 * b ^ 4 * lo ^ 3 ≤ X := by rwa [mul_comm _ (lo ^ 3), ← mul_assoc]
    rw [guard_iff, Bool.and_eq_true_iff, Nat.beq_eq, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero,
      ← squarefree_iff_dvd hd, Nat.coprime_iff_gcd_eq_one, cubeBand_iff hr h hA, and_imp]
  constructor
  · intro ht c hc sc b hb sb hbc a ha ha' hh
    have h₂ : lo ^ 3 * c ^ 5 * b ^ 4 ≤ X := by
      rw [mul_assoc, mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)).trans hh
    have h₁ := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)).trans h₂
    exact (hstep c hc h₁).mp (ht c hc h₁) sc b hb h₂ sb hbc a ha ha' hh
  · intro ht c hc h₁
    exact (hstep c hc h₁).mpr fun sc b hb _ => ht c hc sc b hb

/-- The orientation is part of the statement. The upper bound is on the
smaller of the two positive integers and is inclusive. -/
def Exclusion (N : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ N → Full 2 n → ¬ Full 3 (n + 1)

theorem clear_iff_exclusion {N limit : ℕ} (h : N + 1 < limit ^ 3) :
    Clear (N + 1) 1 limit ↔ Exclusion N := by
  constructor
  · intro hc n hn hu hn₂ hn₃
    obtain ⟨a,b,c,ha,hb,hc',sb,sc,hbc,he⟩ :=
      (full_three_iff (Nat.succ_pos n)).mp hn₃
    change n + 1 = _ at he
    have he' : c ^ 5 * b ^ 4 * a ^ 3 = n + 1 := by rw [he]; ac_rfl
    have ha' : a < limit :=
      (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hc') (Nat.pow_pos hb))).trans_lt
          (by rw [he']; omega))
    have ht := hc c hc' sc b hb sb hbc a ha ha' (by omega) (by omega)
    rw [he', Nat.add_sub_cancel] at ht
    exact ht hn₂
  · intro hn c hc sc b hb sb hbc a ha _ hh hp hf
    apply hn _ (by omega) (by omega) hf
    rw [Nat.sub_add_cancel (by omega)]
    exact (full_three_iff (by omega)).mpr ⟨a,b,c,ha,hb,hc,sb,sc,hbc,by ac_rfl⟩

end Erdos366
