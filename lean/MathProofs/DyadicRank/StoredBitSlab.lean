import MathProofs.DyadicRank.SlabWindow

/-! Consecutive words in a single, possibly dirty bit array. The two
probe counts are those of the underlying one-bit routines. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow narrow_ok)

def get (w : ℕ) (b : Bank) (i : ℕ) := (load w (i * w) b).val

def set (w : ℕ) (b : Bank) (i x : ℕ) := store (i * w) (narrow w x) b

theorem probes (w i x : ℕ) (b : Bank) :
    (fetch w (i * w) b).2 = w ∧ (put w (i * w) (narrow w x) b).2 = w :=
  ⟨fetch_probes .., put_probes ..⟩

variable {w i x : ℕ} {b : Bank}

theorem set_spec (hi : (i + 1) * w ≤ b.size) (hx : x < 2 ^ w) :
    (set w b i x).size = b.size ∧ get w (set w b i x) i = x ∧
      ∀ j, j ≠ i → get w (set w b i x) j = get w b j := by
  rw [Nat.succ_mul] at hi
  obtain ⟨hw, hv⟩ := store_spec (narrow w x) hi
  refine ⟨hw.size, ?_, ?_⟩
  · rw [get, set, hv, narrow_ok _ _ hx]
  intro j hj
  have h : j * w + w ≤ i * w ∨ i * w + w ≤ j * w := by
    rw [← Nat.succ_mul, ← Nat.succ_mul]
    rcases lt_or_gt_of_ne hj with h | h
    · exact .inl (Nat.mul_le_mul_right _ h)
    · exact .inr (Nat.mul_le_mul_right _ h)
  exact congrArg Fin.val (hw.read h)

def write (w : ℕ) : List ℕ → ℕ → Bank → Bank
  | [], _, a => a
  | z :: zs, j, a => write w zs (j + 1) (set w a j z)

def holds (w : ℕ) (b : Bank) : List ℕ → ℕ → Prop
  | [], _ => True
  | z :: zs, j => get w b j = z ∧ holds w b zs (j + 1)

theorem write_spec (xs : List ℕ) (hi : (i + xs.length) * w ≤ b.size)
    (hx : ∀ z ∈ xs, z < 2 ^ w) :
    let a := write w xs i b
    a.size = b.size ∧ (∀ j < i, get w a j = get w b j) ∧ holds w a xs i := by
  induction xs generalizing b i with
  | nil => exact ⟨rfl, fun _ _ => rfl, trivial⟩
  | cons x xs ih =>
    rw [List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega] at hi
    obtain ⟨he, hr, ht⟩ := set_spec ((Nat.mul_le_mul_right w
      (Nat.le_add_right (i + 1) xs.length)).trans hi) (hx _ List.mem_cons_self)
    obtain ⟨hs, hp, hl⟩ := ih (hi.trans_eq he.symm)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    exact ⟨hs.trans he, fun j hj => (hp j (by omega)).trans (ht j hj.ne),
      (hp i (by omega)).trans hr, hl⟩

end DyadicRank.StoredBit.Stream
