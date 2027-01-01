import MathProofs.DyadicRank.StoredLookupPanel
import MathProofs.DyadicRank.StoredProjectWrite
import MathProofs.DyadicRank.StoredPivotReplay

/-! Each dot product pairs the current coefficient with a binary
support query in the retained key file. The only accumulator is a
residue and the count of probes is independent of the sum. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)
open Finset

def sumWords (q : ℕ) (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let z := sumWords q f k
    let t := f k
    ((z.1 + t.1) % q,z.2+t.2)

variable {q n s a fee : ℕ} [Fact q.Prime] {f : ℕ → ℕ × ℕ}

theorem sum_spec (v : Fin a → ZMod q) (hf : ∀ i : Fin a,
    (f i.val).1 = (v i).val ∧ (f i.val).2 ≤ fee) :
    (sumWords q f a).1 = (∑ i, v i).val ∧ (sumWords q f a).2 ≤ a*fee := by
  let g (k : ℕ) := if h : k < a then v ⟨k,h⟩ else 0
  have h (k : ℕ) (hk : k ≤ a) :
      (sumWords q f k).1 = (∑ i ∈ range k, g i).val ∧ (sumWords q f k).2 ≤ k*fee := by
    induction k with
    | zero => simp [sumWords]
    | succ k ih =>
      obtain ⟨he,hc⟩ := ih (by omega)
      obtain ⟨ht,hp⟩ := hf ⟨k,hk⟩
      rw [sumWords,sum_range_succ,Nat.succ_mul]
      refine ⟨?_,Nat.add_le_add hc hp⟩
      exact (congrArg (fun x : ℕ => x % q) (congrArg₂ Nat.add he ht)).trans
        (by rw [show g k = v ⟨k,hk⟩ by simp [g,hk], ZMod.val_add])
  have he := h a le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa [g] using he

def lookupFee (w m : ℕ) := w * (Nat.log2 m + 1)

def term (q s j : ℕ) (l : Frame) (b : Bank) (k : ℕ) :=
  let c := fetch l.w (pos s l.w k) b
  let u := Lookup.query l.base l.w l.m (j*l.a+k) b
  (c.1.val * u.1 % q,c.2 + u.2)

variable {l : Frame} {b : Bank} {c : Fin l.a → ZMod q}
  {B : Matrix (Fin l.a) (Fin n) (ZMod q)}

def Matches (base w m : ℕ) (b : Bank) (A : Matrix (Fin a) (Fin n) (ZMod q)) :=
  ∀ (i : Fin a) (j : Fin n), (Lookup.query base w m (j.val*a+i.val) b).1 = (A i j).val

theorem dot_spec (hv : VectorAt s l.w b c) (hu : Matches l.base l.w l.m b B)
    (j : Fin n) :
    let z := sumWords q (term q s j.val l b) l.a
    z.1 = (StoredPivot.value B c j).val ∧ z.2 ≤ l.a*(l.w+lookupFee l.w l.m) := by
  refine sum_spec (fun i => c i * B i j) ?_
  intro i
  simp only [term,hv i,hu i j,ZMod.val_mul,fetch_probes]
  exact ⟨rfl,Nat.add_le_add_left (Lookup.probes ..) _⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
