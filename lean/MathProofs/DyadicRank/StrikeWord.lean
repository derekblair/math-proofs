import MathProofs.DyadicRank.SieveWrites
import MathProofs.DyadicRank.Bits

/-! Run the sieve's inner comparison and address increment through
ripple adders. The high carry decides whether the next index is in
range. The two table accesses of initialization and scan are separate. -/
namespace DyadicRank.PrimeTable
open Bits

def width (N : ℕ) := Nat.clog 2 (2*(N+1)+1)

theorem room (N : ℕ) : 2*(N+1) < 2^width N := Nat.le_pow_clog (by decide) _

def advance (b N x : ℕ) := adc b x (2^b-(N+1)) 0

theorem advance_spec (N x : ℕ) (hx : x ≤ 2*(N+1)) :
    (advance (width N) N x).2 = width N ∧
      ((advance (width N) N x).1 < 2^width N ↔ x ≤ N) := by
  have h := room N
  rw [advance,adc_spec _ _ _ _ (hx.trans_lt h) (by omega) (by decide)]
  exact ⟨rfl,by dsimp only; omega⟩

def runRow (b N d : ℕ) : ℕ → ℕ → Marks → Marks × ℕ
  | 0, _, a => (a,0)
  | k+1, x, a =>
    let c := advance b N x
    if c.1 < 2^b then
      let next := adc b x d 0
      let s := runRow b N d k next.1 ⟨a.bits.setIfInBounds x true,a.writes+1⟩
      (s.1,c.2+next.2+s.2)
    else (a,c.2)

theorem runRow_spec (N d k x : ℕ) (a : Marks) (hd : d ≤ N+1) (hx : x ≤ 2*(N+1)) :
    let z := runRow (width N) N d k x a
    z.1 = strike N d k x a ∧
      z.2 + 2*width N*a.writes ≤ 2*width N*z.1.writes + width N := by
  induction k generalizing x a with
  | zero => simp [runRow,strike]
  | succ k ih =>
    obtain ⟨hc,he⟩ := advance_spec N x hx
    have hh := room N
    have hn := adc_spec (width N) x d 0 (by omega) (by omega) (by decide)
    simp only [runRow,hc,he,hn,Nat.add_zero,strike]
    split
    next h =>
      obtain ⟨hu,hv⟩ := ih (x+d) ⟨a.bits.setIfInBounds x true,a.writes+1⟩ (by omega)
      refine ⟨hu,?_⟩
      dsimp only at hv ⊢
      rw [Nat.mul_succ] at hv
      omega
    next => exact ⟨rfl,by dsimp only; omega⟩

def runTable (N : ℕ) : ℕ → Marks × ℕ
  | 0 => (⟨Array.replicate (N+1) false,0⟩,0)
  | k+1 =>
    let u := runTable N k
    let x := adc (width N) (k+2) (k+2) 0
    let z := runRow (width N) N (k+2) N x.1 u.1
    (z.1,u.2+x.2+z.2)

theorem runTable_spec (N k : ℕ) (hk : k ≤ N) :
    let z := runTable N k
    z.1 = layers N k ∧ z.2 ≤ 2*width N*(z.1.writes+k) := by
  induction k with
  | zero => simp [runTable,layers]
  | succ k ih =>
    obtain ⟨hu,hv⟩ := ih (by omega)
    have hh := room N
    have hn := adc_spec (width N) (k+2) (k+2) 0 (by omega) (by omega) (by decide)
    obtain ⟨he,hc⟩ := runRow_spec N (k+2) N (k+2+(k+2)) (runTable N k).1 (by omega) (by omega)
    simp only [runTable,hn,Nat.add_zero,layers,cross]
    refine ⟨he.trans (by rw [hu]),?_⟩
    rw [Nat.mul_add] at hv ⊢
    rw [Nat.mul_succ]
    omega

theorem columns_le (N : ℕ) :
    (runTable N N).2 ≤ 2*width N*((Nat.clog 2 N + 2)*N) := by
  obtain ⟨he,hc⟩ := runTable_spec N N le_rfl
  rw [he] at hc
  rw [Nat.succ_mul (Nat.clog 2 N+1)]
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (writes_le N) _))

def enumerate (N : ℕ) :=
  let t := runTable N N
  ((List.range (N+1)).filter (accept t.1.bits),t.2)

theorem enumerate_eq (N : ℕ) :
    (enumerate N).1 = scan N ∧ (enumerate N).2 ≤ 2*width N*((Nat.clog 2 N+2)*N) := by
  exact ⟨by simp only [enumerate,(runTable_spec N N le_rfl).1,scan],columns_le N⟩

end DyadicRank.PrimeTable
