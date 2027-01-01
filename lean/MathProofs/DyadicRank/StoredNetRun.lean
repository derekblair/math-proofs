import MathProofs.DyadicRank.StoredNetEmit

/-! Formula emission preserves the live prefix, even if several
input ports point at a single result in an earlier table. -/
namespace DyadicRank.StoredNet
open Tape (Formula Gate run)
open Tape.Formula (File slot size value)
variable {I J K : Type} [DecidableEq J] [CommRing K] {k : ℕ}

theorem write_run (f : I → File J k) (a : Formula I) (s : ℕ)
    (hf : ∀ i, Live s (f i)) (hs : s+a.size ≤ k+1) (x : File J k → K) :
    ∃ y : File J k → K, (∀ u, run (write f a s u) x = run u y) ∧
      Keeps s x y ∧ y (slot J k s) = value (x ∘ f) a := by
  induction a generalizing s x with
  | lit z =>
    rw [size] at hs
    refine ⟨Function.update x (slot J k s) (z : K),fun _ => rfl,?_,by rw [Function.update_self,value]⟩
    intro i hi
    exact Function.update_of_ne (hi.ne (by omega)) _ _
  | leaf i =>
    rw [size] at hs
    have h : s ≤ k := by omega
    let j := slot J k s
    let y := Function.update x j 1
    refine ⟨Function.update y j (y j * y (f i)),?_,?_,?_⟩
    · intro u
      simp only [write,run,Tape.eval,Int.cast_one,y,j]
    · intro l hl
      simp only [y,j,Function.update_of_ne (hl.ne h)]
    · simp only [y,j,Function.update_self,Function.update_of_ne ((hf i).ne h),
        one_mul,value,Function.comp_apply]
  | node m a b ia ib =>
    rw [size] at hs
    obtain ⟨y,ra,ka,va⟩ := ia s hf (by omega) x
    obtain ⟨z,rb,kb,vb⟩ := ib (s+1) (fun i => (hf i).weaken (Nat.le_succ _)) (by omega) y
    let i := slot J k s
    let j := slot J k (s+1)
    let g := if m then Gate.mul i j else Gate.add i j
    refine ⟨Function.update z i (Tape.eval g z),?_,?_,?_⟩
    · intro u
      rw [write,ra,rb,run]
    · intro l hl
      rw [Function.update_of_ne (hl.ne (by omega))]
      exact ka.chain kb (Nat.le_succ _) l hl
    · have he := (kb _ (live_slot (Nat.lt_succ_self s) (by omega))).trans va
      have hv : y ∘ f = x ∘ f := funext (fun l => ka _ (hf l))
      rw [hv] at vb
      rw [Function.update_self]
      cases m
      · exact congrArg₂ (· + ·) he vb
      · exact congrArg₂ (· * ·) he vb

end DyadicRank.StoredNet
