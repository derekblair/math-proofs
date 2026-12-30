import MathProofs.DyadicRank.StoredQuotCheck

/-! Logical generation schedule after a successful guard. Rebuild
the right panel. Tally the expansion itself, pay for the reverse
probes of the diagonal and charge tree visits and list transfers. -/
noncomputable section
namespace DyadicRank.StoredQuot
open Finset Batch
open Route (Input)
open MomentTwin (Maps transpose transposePrice transpose_bound)
open Sieve.Pinned.Discovery (prepare prepare_cost keys walkRate testRate)
variable {n U : ℕ}

def binFee (f : Fin n → Fin n) := (transpose (fun x => [f x])).2

theorem bin_bound (f : Fin n → Fin n) : binFee f ≤ transposePrice n n (bits n) := by
  have h := transpose_bound (fun x => [f x])
  simpa only [binFee,Arena.entries,List.length_cons,List.length_nil,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,Nat.zero_add,Nat.mul_one] using h

def rowRate (n : ℕ) := 10*(Route.height n+1)+12

def emitFee (N : Input n) (p : ℕ) :=
  let C := labels N
  let b := prepare N
  let c := restrict N C.right
  let m := ∑ x ∈ (reps C.left).toFinset, (Sieve.Pinned.Discovery.expand (keys c.1) (keys b.1 x)).length
  binFee C.left + binFee C.right + b.2 + c.2 +
    (n+1+Arena.entries N)*rowRate n + m*(walkRate n+testRate n p) +
    5*(generate N p).code.length

def emitPrice (n e p U : ℕ) :=
  let t := transposePrice n n (bits n)
  t+t+panelPrice n e+panelPrice n e+
    (n+1+e)*rowRate n+U*(walkRate n+testRate n p)+5*(U*rate p)

theorem emit_bound (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (he : Arena.entries N ≤ U)
    (hh : count N (labels N) ≤ U) : emitFee N p ≤ emitPrice n (Arena.entries N) p U := by
  have hl := (generate_spec N p).2.2.trans (fit p hn he hh)
  dsimp only [emitFee]
  rw [expansion]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (bin_bound _) (bin_bound _)) (prepare_cost N))
    (restrict_bound N _ le_rfl)) _) (Nat.mul_le_mul_right _ hh)) (Nat.mul_le_mul_left _ hl)

def setup (N : Input n) (p U : ℕ) :=
  checkFee N (labels N) U + if (over N (labels N) U).1 then 0 else emitFee N p

theorem setup_bound (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (he : Arena.entries N ≤ U) :
    setup N p U ≤ checkPrice n (Arena.entries N) U + emitPrice n (Arena.entries N) p U := by
  unfold setup
  refine Nat.add_le_add (check_bound N U) ?_
  rw [(over_spec N (labels N) U).1]
  split
  · exact Nat.zero_le _
  next h => exact emit_bound N p hn he (le_of_not_gt (fun hx => h (decide_eq_true hx)))

end DyadicRank.StoredQuot
