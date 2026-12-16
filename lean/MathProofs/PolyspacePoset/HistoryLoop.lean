import MathProofs.PolyspacePoset.HistoryWrite

/-! One input-independent loop performs n successive table
updates. A step can inspect the tape left by earlier iterations.
The proof charges for every record and for the loop tests. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {X : Type}

def Stage (n : X → ℕ) (u v : X → Strip) :=
  ∃ t, Poly t ∧ ∃ p, ∀ x, Runs p (layout (u x) (initialReg (n x)) [])
    (layout (v x) (initialReg (n x)) []) (t (n x))

theorem Stage.trans {n : X → ℕ} {u v w : X → Strip}
    (g : Stage n u v) (h : Stage n v w) : Stage n u w := by
  obtain ⟨a,pa,p,l⟩ := g
  obtain ⟨b,pb,q,r⟩ := h
  exact ⟨_,pa.add pb,.seq p q,fun x => Runs.seq (l x) (r x)⟩

theorem record_loop {n a : ℕ} (u : ℕ → Strip) (p : Prog)
    (step : ∀ i < n, Runs p (recordFile n (n-i) 0 (u i))
      (recordFile n (n-(i+1)) 0 (u (i+1))) a) :
    Runs (.loop (positive 1) p) (recordFile n n 0 (u 0))
      (layout (u n) (initialReg n) []) (n*(1+a)+1) := by
  suffices g : ∀ k i, i+k = n → Runs (.loop (positive 1) p) (recordFile n k 0 (u i))
      (layout (u n) (initialReg n) []) (k*(1+a)+1) by
    exact g n 0 (Nat.zero_add n)
  intro k
  induction k with
  | zero =>
    intro i e
    have h : i = n := by omega
    rw [h,recordFile,counters_end,Nat.zero_mul,Nat.zero_add]
    exact Runs.exitLoop rfl
  | succ k ih =>
    intro i e
    have b := step i (by omega)
    rw [show n-i = k+1 by omega,show n-(i+1) = k by omega] at b
    rw [Nat.succ_mul,show k*(1+a)+(1+a)+1 = 1+a+(k*(1+a)+1) by omega]
    exact Runs.again rfl b (ih (i+1) (by omega))

abbrev Round (n : X → ℕ) := Σ x, Fin (n x)

def roundScope (n : X → ℕ) (u : X → ℕ → Strip) : Scope (Round n) where
  size y := n y.1
  depth := 2
  value y i := some (if i = 0 then n y.1 else n y.1-y.2.val)
  tape y := u y.1 y.2.val

theorem round_fit {n : X → ℕ} {u : X → ℕ → Strip} (y : Round n) :
    Fits (roundScope n u) y 2 (counters (n y.1) (n y.1-y.2.val) 0) := by
  constructor
  · intro i hi v e
    change i < 2 at hi
    match i with
    | 0 | 1 => simpa [roundScope,counters] using e
    | _+2 => omega
  · intro i hi
    match i with
    | 0 | 1 => omega
    | 2 | _+3 => rfl

end PolyspacePoset.Store.Physical.Builder
