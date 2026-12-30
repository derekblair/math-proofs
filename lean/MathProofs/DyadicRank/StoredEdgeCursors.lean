import MathProofs.DyadicRank.StoredEdgeStart

/-! Compute both exclusive ends before changing the input. A single
multiply-add routine also supplies the first address beyond the gap. -/
namespace DyadicRank.StoredEdge
open Batch (bits bits_le)
open StoredTrie (stride)
open StoredLinked (firstCell width widths)
variable {A n e k d j : ℕ}

def offset (A j k d : ℕ) :=
  let x := Wide.multiply A k A d
  let z := Bits.adc A j x.1 0
  (z.1,x.2+z.2)

theorem offset_eq (hk : k < 2^A) (hd : d < 2^A) (hj : j+k*d < 2^A) :
    offset A j k d = (j+k*d,2*A*A+A) := by
  have hx : k*d < 2^A := by omega
  simp only [offset,Wide.multiply_spec A k A d hk hd hx,
    Bits.adc_spec A j (k*d) 0 (by omega) hx (by decide),Nat.add_zero]

def setup (A n e w : ℕ) :=
  let h := Bits.adc A n 0 1
  let t := Bits.adc A e n 0
  let u := Bits.adc A w w 0
  let v := Bits.adc A A A 1
  let s := offset A 1 h.1 A
  let i := offset A s.1 t.1 u.1
  let b := offset A s.1 t.1 v.1
  (h.1,t.1,i.1,b.1,h.2+t.2+u.2+v.2+s.2+i.2+b.2)

def setupFee (A : ℕ) := 4*A+3*(2*A*A+A)

theorem limits (n e : ℕ) :
    let A := width n e
    n+1 < 2^A ∧ e+n < 2^A ∧ stride A < 2^A ∧ bits n ≤ A := by
  intro A
  have h : 1+(n+1+(e+n))*stride A < 2^A := StoredTrie.width_spec _
  have hu := Nat.le_mul_of_pos_right (n+1+(e+n)) (show 0 < stride A by unfold stride; omega)
  have hv := Nat.le_mul_of_pos_left (stride A) (show 0 < n+1+(e+n) by omega)
  exact ⟨by omega,by omega,by omega,bits_le (by omega)⟩

theorem setup_eq (n e : ℕ) :
    let A := width n e
    setup A n e (bits n) =
      (n+1,e+n,atPair A n (bits n) (e+n),atCell A n (e+n),setupFee A) := by
  intro A
  have hh : n+1 < 2^A ∧ e+n < 2^A ∧ stride A < 2^A ∧ bits n ≤ A := limits n e
  obtain ⟨hn,ht,hd,hw⟩ := hh
  have ha : atCell A n (e+n) < 2^A := (widths n e).2
  have hi := (before_cell hw n (e+n)).trans_lt ha
  have hs : firstCell A n < 2^A := (Nat.le_add_right _ _).trans_lt ha
  have hx : A < 2^A := Nat.lt_two_pow_self
  have hu : bits n+bits n < 2^A := (Nat.add_le_add hw hw).trans_lt
    (lt_trans (Nat.lt_succ_self _) hd)
  have h1 := offset_eq (j := 1) hn hx hs
  have h2 := offset_eq (j := firstCell A n) ht hu hi
  have h3 := offset_eq (j := firstCell A n) ht hd ha
  unfold firstCell at h2 h3
  unfold stride at h3
  have hc : A+A+A+A+(2*A*A+A)+(2*A*A+A)+(2*A*A+A) = setupFee A := by
    unfold setupFee
    ring
  simp only [setup,Bits.adc_spec A n 0 1 (by omega) (by omega) (by decide),
    Bits.adc_spec A e n 0 (by omega) (by omega) (by decide),
    Bits.adc_spec A (bits n) (bits n) 0 (by omega) (by omega) (by decide),
    Bits.adc_spec A A A 1 hx hx (by decide),Nat.add_zero,h1,h2,h3,hc,
    atPair,atCell,firstCell,stride]

end DyadicRank.StoredEdge
