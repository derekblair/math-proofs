import MathProofs.Sheehan.EightCutCensus.Parallel.Bits

/-!
# Exhaustion by intervals of binary words

A row gives the minimum and maximum of a prefix interval. The low bits
are free, the high bits are fixed. The next row must start exactly one
past the last word of the current row. The bits are stored by columns
so a right shift compares each row to its successor.
-/

namespace Sheehan.EightCutCensus.Parallel

variable {α : Type} {l : List α} {i j o : Nat} {a b : α → Nat}

/-- The least significant coordinate is first. -/
def code (x : α → Bool) : List α → Nat
  | [] => 0
  | e :: t => 2 * code x t + (x e).toNat

def readAt (i : Nat) (a : α → Nat) := fun e => (a e).testBit i

lemma code_lt (x : α → Bool) : code x l < 2^l.length := by
  induction l with
  | nil => simp [code]
  | cons e t ih => rw [code,List.length_cons,pow_succ]; cases x e <;> simp <;> omega

lemma code_mono {x y : α → Bool} (h : ∀ e ∈ l, x e = true → y e = true) :
    code x l ≤ code y l := by
  induction l with
  | nil => exact le_rfl
  | cons e t ih =>
    have hs := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    have he := h e List.mem_cons_self
    rw [code,code]
    cases hx : x e <;> cases hy : y e <;> simp [hx,hy] at he ⊢ <;> omega

lemma code_eq {x y : α → Bool} (h : code x l = code y l) : ∀ e ∈ l, x e = y e := by
  induction l with
  | nil => simp
  | cons v t ih =>
    rw [code,code] at h
    have aux : code x t = code y t ∧ x v = y v := by
      cases ha : x v <;> cases hb : y v <;> simp [ha,hb] at h ⊢ <;> omega
    exact List.forall_mem_cons.mpr ⟨aux.2,ih aux.1⟩

def equal (o : Nat) (a b : α → Nat) (l : List α) :=
  everyBit o l fun e => same o (a e) (b e)

lemma reads_equal (ho : Reads i o) :
    Reads i (equal o a b l) ↔ code (readAt i a) l = code (readAt i b) l := by
  rw [equal,reads_every ho]
  simp only [reads_same ho]
  constructor
  · intro h
    apply le_antisymm
    · exact code_mono fun v hv => (h v hv).mp
    · exact code_mono fun v hv => (h v hv).mpr
  · intro h v hv
    exact Bool.eq_iff_iff.mp (code_eq h v hv)

def less (o : Nat) (a b : α → Nat) : List α → Nat
  | [] => 0
  | e :: t => less o a b t ||| (equal o a b t &&& inv o (a e) &&& b e)

lemma reads_less (ho : Reads i o) :
    Reads i (less o a b l) ↔ code (readAt i a) l < code (readAt i b) l := by
  induction l with
  | nil => simp [code,less]
  | cons e t ih =>
    rw [less, reads_or, reads_and, reads_and, ih, reads_equal ho, reads_inv ho,code,code]
    unfold Reads readAt
    cases (a e).testBit i <;> cases (b e).testBit i <;> simp <;> omega

def successor (o : Nat) (a b : α → Nat) : List α → Nat
  | [] => 0
  | e :: t => (inv o (a e) &&& b e &&& equal o a b t) |||
      (a e &&& inv o (b e) &&& successor o a b t)

lemma reads_successor (ho : Reads i o) :
    Reads i (successor o a b l) ↔ code (readAt i a) l + 1 = code (readAt i b) l := by
  induction l with
  | nil => simp [code,successor]
  | cons e t ih =>
    simp only [successor, reads_or, reads_and, reads_inv ho, reads_equal ho, ih,code]
    unfold Reads readAt
    cases (a e).testBit i <;> cases (b e).testBit i <;> simp <;> omega

def blockRange (o : Nat) (a b : α → Nat) : List α → Nat
  | [] => o
  | e :: t => equal o a b (e::t) |||
      (inv o (a e) &&& b e &&& blockRange o a b t)

theorem between (ho : Reads i o) (hp : Reads i (blockRange o a b l)) {x : α → Bool}
    (ha : code (readAt i a) l ≤ code x l) (hb : code x l ≤ code (readAt i b) l) :
    ∀ e ∈ l, (Reads i (a e) → x e = true) ∧ (x e = true → Reads i (b e)) := by
  induction l with
  | nil => simp
  | cons e t ih =>
    rw [blockRange, reads_or, reads_equal ho, reads_and, reads_and, reads_inv ho] at hp
    rcases hp with h | ⟨⟨h,h'⟩,ht⟩
    · intro v hv
      have rfl' := code_eq (le_antisymm ha (hb.trans h.ge)) v hv
      have r := code_eq (le_antisymm hb (h.ge.trans ha)) v hv
      change (readAt i a v = true → x v = true) ∧ (x v = true → readAt i b v = true)
      rw [rfl', r]
      simp
    · rw [List.forall_mem_cons]
      refine ⟨⟨fun hh => (h hh).elim, fun _ => h'⟩,ih ht ?_ ?_⟩
      · rw [code, code] at ha
        have := Bool.toNat_le (x e)
        omega
      · rw [code, code] at hb
        have := Bool.toNat_le (readAt i b e)
        omega

/-- Adjacent inclusive prefix intervals cover the half-open batch range. -/
lemma locate {w u : Nat} (hw : 0 < w)
    (hs : mask (w-1) &&& successor (mask w) b (fun e => a e >>> 1) l = mask (w-1))
    (h₀ : code (readAt 0 a) l ≤ u) (h₁ : u ≤ code (readAt (w-1) b) l) :
    ∃ i < w, code (readAt i a) l ≤ u ∧ u ≤ code (readAt i b) l := by
  have step (j : Nat) (hj : j < w-1) :
      code (readAt j b) l + 1 = code (readAt (j+1) a) l := by
    have h := (reads_successor (reads_mask.mpr (show j < w by omega))).mp
      (reads_full hs (reads_mask.mpr hj))
    have he : readAt j (fun e => a e >>> 1) = readAt (j+1) a := by
      funext e
      exact Bool.eq_iff_iff.mpr reads_shift
    rwa [he] at h
  suffices ∀ k < w, u ≤ code (readAt k b) l →
      ∃ i < w, code (readAt i a) l ≤ u ∧ u ≤ code (readAt i b) l from
    this (w-1) (by omega) h₁
  intro k
  induction k with
  | zero => exact fun _ hu => ⟨0,hw,h₀,hu⟩
  | succ k ih =>
    intro hk hu
    by_cases he : u ≤ code (readAt k b) l
    · exact ih (by omega) he
    · exact ⟨_,hk,by rw [← step k (by omega)]; omega,hu⟩

end Sheehan.EightCutCensus.Parallel
