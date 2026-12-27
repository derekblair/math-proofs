import MathProofs.DyadicRank.BufferStack
import MathProofs.DyadicRank.SharedProjection

/-! Depth-first buffer reservations for the materialized projection.
The caller supplies the output area of each recursive job. The
coefficient bank, scalar registers and descriptors are separate. -/
namespace DyadicRank.Shared
open BufferStack
open Cache.Slots.Deferred.Direct (inverseMoves layerMoves tilesCover)
open TileGrid (count)

/-- The first 48 slots are products, the last two are reused for
the next pair of input mixes. A slot is a whole child square. -/
def tensorPlan : ℕ → Plan
  | 0 => .frame 0 .empty
  | j+1 => .frame (50*(4^j)^2) (BufferStack.copies (tensorPlan j) 48)

def cropPlan (d : ℕ) : Plan :=
  let j := Nat.clog 4 d
  .frame ((4^j)^2) (tensorPlan j)

/-- Four child outputs fill one full square. For each of the three
residuals and three joins retain even the intermediate full squares.
The last sum can write into the caller's output. -/
def inversePlan : ℕ → Plan
  | 0 => .frame 0 .empty
  | m+1 =>
    let child := inversePlan m
    let product := cropPlan (2^(m+1))
    .frame (31*(2^(m+1))^2)
      (.seq (BufferStack.copies (.seq child (BufferStack.copies product 2)) 3) (.seq child (BufferStack.copies product 12)))

theorem tensor_peak (j : ℕ) : peak (tensorPlan j) ≤ 4*(4^j)^2 := by
  induction j with
  | zero => simp [tensorPlan,peak]
  | succ j ih =>
    rw [tensorPlan,peak,pow_succ (4:ℕ) j,mul_pow,show (4:ℕ)^2 = 16 by decide]
    have h := (peak_copies (tensorPlan j) 48).trans ih
    omega

theorem crop_peak {d : ℕ} (hd : 0 < d) : peak (cropPlan d) ≤ 80*d^2 := by
  have hp : 4^(Nat.clog 4 d) ≤ 4*d := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ d from hd) with e|h
    · rw [← e,Nat.clog_one_right]; decide
    · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
      have h₂ := Nat.clog_pos (by decide : 1 < 4) h
      rw [← Nat.succ_pred_eq_of_pos h₂,pow_succ]
      omega
  have hu := Nat.pow_le_pow_left hp 2
  rw [mul_pow,show (4:ℕ)^2 = 16 by decide] at hu
  have ht := tensor_peak (Nat.clog 4 d)
  rw [cropPlan,peak]
  omega

/-- A dyadic side needs at most one further doubling for a tensor
square. Arbitrary crop sides can require nearly a factor of four. -/
theorem dyadic_crop_peak (m : ℕ) : peak (cropPlan (2^m)) ≤ 20*(2^m)^2 := by
  let k := (m+1)/2
  have he : (4:ℕ)^k = 2^(2*k) := by rw [pow_mul,show (2:ℕ)^2 = 4 by decide]
  have hm : (2:ℕ)^m ≤ 4^k := by
    rw [he]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have hp : (4:ℕ)^Nat.clog 4 (2^m) ≤ 2^m*2 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.clog_le_of_le_pow hm)).trans ?_
    rw [he,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have hu := Nat.pow_le_pow_left hp 2
  rw [mul_pow,show (2:ℕ)^2 = 4 by decide] at hu
  have ht := tensor_peak (Nat.clog 4 (2^m))
  rw [cropPlan,peak]
  omega

theorem inverse_peak (m : ℕ) : peak (inversePlan m) ≤ 51*(2^m)^2 := by
  induction m with
  | zero => simp [inversePlan,peak]
  | succ m ih =>
    have h : peak (inversePlan m) ≤ 20*(2^(m+1))^2 := by
      rw [pow_succ (2:ℕ) m,mul_pow,show (2:ℕ)^2 = 4 by decide]
      omega
    have hc := dyadic_crop_peak (m+1)
    have hp := (peak_copies (.seq (inversePlan m) (BufferStack.copies (cropPlan (2^(m+1))) 2)) 3).trans
      (max_le h ((peak_copies (cropPlan (2^(m+1))) 2).trans hc))
    have hq := max_le h ((peak_copies (cropPlan (2^(m+1))) 12).trans hc)
    rw [inversePlan,peak,peak]
    exact (Nat.add_le_add_left (max_le hp hq) _).trans (by omega)

theorem tensor_steps (j : ℕ) : steps (tensorPlan j) ≤ MomentGrid.moves j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tensorPlan,steps_frame,steps_copies,MomentGrid.moves]
    have h : 0 < ((4:ℕ)^j)^2 := by positivity
    omega

theorem crop_steps {d : ℕ} (hd : 0 < d) :
    steps (cropPlan d) ≤ MomentGrid.moves (Nat.clog 4 d) + 2*d^2 := by
  rw [cropPlan,steps_frame]
  have h : 0 < d^2 := by positivity
  have := tensor_steps (Nat.clog 4 d)
  omega

theorem inverse_steps (B m : ℕ) : steps (inversePlan m) ≤ inverseMoves B m := by
  induction m with
  | zero => rw [inversePlan,steps_frame,inverseMoves]; change 2+0 ≤ _; omega
  | succ m ih =>
    simp only [inversePlan,steps_frame,steps_seq,steps_copies,inverseMoves,layerMoves]
    have := crop_steps (show 0 < 2^(m+1) by positivity)
    omega

def triples (x s : ℕ) := count x s * count s s * count s s

/-- Keep the reduced rectangle, output, dyadic inverse, every cropped
tile and two gather buffers. The two phases reuse the rest of the stack. -/
def projectionPlan (x s : ℕ) : Plan :=
  let m := Nat.clog 2 s
  .frame (2*x*s + (2^m)^2 + triples x s*s^2 + 2*s^2)
    (.seq (inversePlan m) (BufferStack.copies (cropPlan s) (triples x s)))

theorem tile_area {x s : ℕ} (hs : 0 < s) (hx : s ≤ x) :
    triples x s * s^2 ≤ 2*x*s := by
  have h := MomentGrid.single hs le_rfl
  have ht : triples x s ≤ count x s := by
    simpa only [triples,mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (le_refl (count x s)) h) h
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ht).trans (tilesCover x s hs hx).2)

/-- Round the coefficient up to a power of two so the reservation
can be computed from a rectangle length by one fixed shift. -/
theorem projection_peak {x s : ℕ} (hx : s ≤ x) :
    peak (projectionPlan x s) ≤ 1 + 256*x*s := by
  by_cases hs : s = 0
  · subst s
    simp [projectionPlan,triples,count,BufferStack.copies,peak,inversePlan]
  have hp := Nat.pos_of_ne_zero hs
  have ht := tile_area hp hx
  have hi := (inverse_peak (Nat.clog 2 s)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Fermat.two_pow_clog_lt hp).le 2))
  have hc := (peak_copies (cropPlan s) (triples x s)).trans (crop_peak hp)
  have hu := Nat.pow_le_pow_left (Fermat.two_pow_clog_lt hp).le 2
  rw [mul_pow,show (2:ℕ)^2 = 4 by decide] at hu hi
  have hw : s^2 ≤ x*s := by rw [sq]; exact Nat.mul_le_mul_right _ hx
  dsimp only [projectionPlan]
  rw [peak,peak]
  simp only [mul_assoc] at ht ⊢
  omega

theorem projection_steps (B x s : ℕ) :
    steps (projectionPlan x s) ≤ 2 + Cache.Slots.Deferred.Direct.operands B x s := by
  dsimp only [projectionPlan]
  rw [steps_frame,steps_seq,steps_copies,Cache.Slots.Deferred.Direct.operands]
  refine Nat.add_le_add_left (Nat.add_le_add (inverse_steps B _) ?_) _
  by_cases hs : s = 0
  · simp [hs,triples,count]
  · rw [MomentGrid.gridMoves,triples]
    apply Nat.mul_le_mul_left
    have := crop_steps (Nat.pos_of_ne_zero hs)
    omega

end DyadicRank.Shared
