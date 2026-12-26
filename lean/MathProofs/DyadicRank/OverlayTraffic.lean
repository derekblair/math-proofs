import MathProofs.DyadicRank.OverlaySpace

/-! Bit transfers of the logical payload. Read and replace only
the low block at each reverse step. Cursor and shift circuitry,
the supplier, the workspace and arithmetic scratch are separate. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
variable {W : Type} {b k i t : ℕ}

private theorem low_eq (x d b : ℕ) :
    let v := x % 2^(2*(d+b))
    v % 2^(2*d) = x % 2^(2*d) ∧ v / 2^(2*d) = x / 2^(2*d) % 2^(2*b) := by
  let a := 2^(2*d)
  let c := 2^(2*b)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  let y := x%a + a*(x/a%c)
  have he : y + a*c*(x/a/c) = x := by
    calc
      _ = x%a + a*(x/a%c + c*(x/a/c)) := by unfold y; ring
      _ = x := by rw [Nat.mod_add_div,Nat.mod_add_div]
  have hy : y < a*c := by
    have hh := block_lt (d := 2*d) (e := 2*b) (Nat.mod_lt x ha) (Nat.mod_lt (x/a) hc)
    rw [pow_add] at hh
    exact hh
  have hm := (Nat.div_mod_unique (Nat.mul_pos ha hc)).mpr ⟨he,hy⟩
  have hd := (Nat.div_mod_unique ha).mpr
    (And.intro (rfl : x%a + a*(x/a%c) = y) (Nat.mod_lt x ha))
  have hp : 2^(2*(d+b)) = a*c := by simp only [Nat.mul_add,pow_add,a,c]
  intro v
  have hv : v = y := by unfold v; rw [hp,hm.2]
  rw [hv]
  exact ⟨hd.2,hd.1⟩

/-- The low block alone gives the two old fields and the next prime.
The complementary high block is preserved by fixed_prefix. -/
theorem window_read (p : Payload W k) (hk : b*(i+1) ≤ k) :
    let v := p.1.val % 2^(2*room b k i)
    let d := room b k (i+1)
    v % 2^(2*d) = p.1.val % 2^(2*d) ∧ v / 2^(2*d) = firstPrime b i p := by
  have he := low_eq p.1.val (room b k (i+1)) b
  rw [grow hk] at he
  exact he

/-- Before push i, read the occupied stack and write one more slot. -/
def pushes (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pushes b i + (2*(b*i) + 2*(b*(i+1)))

/-- At cursor i+1, read and replace the low 2*room b k i bits. -/
def pops (b k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 4*room b k i + pops b k i

/-- Pair the push and pop at the same index. Their combined cost
is independent of that index. -/
theorem paired (hk : b*t ≤ k) :
    pushes b t + pops b k t = t*(4*k+2*b) := by
  induction t with
  | zero => simp [pushes,pops]
  | succ i ih =>
    have hi := (Nat.mul_le_mul_left b (Nat.le_succ i)).trans hk
    have hp := ih hi
    rw [pushes,pops,Nat.succ_mul i,Nat.mul_succ b,room]
    omega

/-- After loading, read the occupied stack and write the initial
double word. At exit read the low k bits for the signed decoder. -/
def traffic (b k t : ℕ) :=
  pushes b t + (2*(b*t)+2*k) + pops b k t + k

theorem traffic_eq (hk : b*t ≤ k) :
    traffic b k t = t*(4*k+4*b) + 3*k := by
  unfold traffic
  rw [show t*(4*k+4*b) = t*(4*k+2*b) + 2*(b*t) by ring,← paired hk]
  ring

/-- Compare two separate units on this schedule, payload bits
transferred and adder columns. No running time conversion is assumed. -/
theorem traffic_le (hk : b*t+1 ≤ k) :
    traffic b k t ≤ t*Radix.fee b k + 3*k := by
  rw [traffic_eq ((Nat.le_succ _).trans hk)]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have hb : b ≤ b*k := Nat.le_mul_of_pos_right b (by omega)
  unfold Radix.fee digitCost
  rw [show 4*(b+1)*k = 4*(b*k+k) by ring]
  omega

end DyadicRank.Radix.PrimeTape.Overlay
