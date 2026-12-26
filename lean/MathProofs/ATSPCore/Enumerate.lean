import MathProofs.ATSPCore.Envelope

/-! Depth-first bounded sequences with a skip at each position. Each
node pays for its local bookkeeping even on repeated specifications. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def seqFee (m b d : ℕ) := d+scanCost m b+unitCost b

def sequence (c : Arithmetic b) (d : ℕ) (S : Finset X) (z : Y) (put : X → Y → Y) :
    ℕ → (Y → Run (Scalar b)) → Run (Scalar b)
  | 0, f => Run.pre d d (f z)
  | j+1, f =>
    Run.pre d d (joinNet c.least (sequence c d S z put j f)
      (fold c S.toList fun x => sequence c d S z put j fun y => f (put x y)))

lemma positive_mul {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := Nat.mul_pos hx hy

lemma next_bound (c : Arithmetic b) (d : ℕ) (S : Finset X)
    {r : Run (Scalar b)} {z : Option ℤ} (f : X → Run (Scalar b)) (g : X → Option ℤ)
    (pos : 1 ≤ w) (skip : FitsRun r z w p)
    (put : ∀ x ∈ S, FitsRun (f x) (g x) w p) :
    FitsRun (Run.pre d d (joinNet c.least r (fold c S.toList f)))
      (Word.better z (Word.best S g)) ((S.card+1)*w) (p+seqFee S.card b d) := by
  let M := (S.card+1)*w
  have h : 1 ≤ M := positive_mul (by omega) pos
  have le := factor h (seqFee S.card b d)
  have cost : scalarTicks b ≤ unitCost b := Nat.le_add_left ..
  apply ((Models.best skip (fold_bound c S f g put) c).pre d d).mono
  · rw [Nat.mul_add,← mul_assoc S.card w p, Nat.succ_mul S.card w,add_mul _ w p]
    unfold M at le
    unfold seqFee scanCost at le ⊢
    rw [Nat.succ_mul S.card w] at le
    omega
  simp only [seqFee,scanCost,unitCost]
  omega

def seqCap (m b d k p : ℕ) := d+p+k*seqFee m b d

theorem sequence_bound [DecidableEq Y] (c : Arithmetic b) (d : ℕ) (S : Finset X)
    (z : Y) (put : X → Y → Y) (k : ℕ) (f : Y → Run (Scalar b)) (g : Y → Option ℤ)
    (pos : 1 ≤ w) (h : ∀ y ∈ sequenceSet S z put k, FitsRun (f y) (g y) w p) :
    FitsRun (sequence c d S z put k f) (Stream.choices S z put k g)
      ((S.card+1)^k*w) (seqCap S.card b d k p) := by
  induction k generalizing f g with
  | zero =>
    simp only [sequence,Stream.choices,seqCap,pow_zero,one_mul,zero_mul,add_zero]
    exact (h z (by simp [sequenceSet])).pay pos d
  | succ k ih =>
    rw [sequenceSet] at h
    rw [sequence,Stream.choices,pow_succ',mul_assoc,seqCap,Nat.succ_mul k,← add_assoc]
    apply next_bound c d S _ _ (positive_mul (Nat.one_le_pow _ _ (by omega)) pos)
    · exact ih _ _ fun y hy => h y (mem_union_left _ hy)
    intro x hx
    apply ih
    exact fun y hy => h _ (mem_union_right _ (mem_image.mpr
      ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩))

lemma seqCap.mono {j d : ℕ} (hk : k ≤ j) (hp : p ≤ q) :
    seqCap m b d k p ≤ seqCap m b d j q :=
  Nat.add_le_add (Nat.add_le_add_left hp _) (Nat.mul_le_mul_right _ hk)

end ATSPCore.Meter
