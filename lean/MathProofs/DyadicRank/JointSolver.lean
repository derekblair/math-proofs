import MathProofs.DyadicRank.JointOpening
import MathProofs.DyadicRank.ShiftSolver

/-! One preparation and screen for any finite family of store queries
with a common radius. The budget separates the opening, modulus and
bank from the per-coordinate input, query and reconstruction work. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Shared.Ram (Mem)
variable {I : Type} [Fintype I] {n r : ℕ}

def jointSolve (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (u : I → StoreQuery o) (old : BankWord n M p) :=
  let a := prepareHost A α o N M p
  let D := max 1 a.divisor
  let B := WordSieve.bound n M p
  let ps := σ.run D (Radix.requests B)
  let h := Radix.certified σ D B (Nat.lt_of_succ_le (le_max_left _ _))
  let e := hostScreen σ A α o N hr hp M p
  let f := hostFeed o (word n (Arena.entries N)) (ramWidth n (depth o) α) M p u a
  let y := Radix.Joint.run (qs := ps.1) (WordSieve.wide n M p) B f a.seed h e.2.2.2.2 e.1 old
  (y.1,a.cost+ps.2+y.2)

def jointBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c s : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let t := Radix.requests (WordSieve.bound n M p)
  let H := opening n b (word n (Arena.entries N)) addr r d
  let C := inputTraffic n b M p addr + c
  hostBudget A α o N r M p + (σ.run D t).2 +
    Radix.Joint.limit b (WordSieve.wide n M p) t H C s

set_option maxHeartbeats 1000000 in
theorem jointSolve_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (u : I → StoreQuery o) (z : I → ℤ) (c : ℕ)
    (hz : ∀ i, |z i| ≤ (WordSieve.bound n M p : ℤ))
    (hu : Answers o N r (WordSieve.bits n M p) u z c) (old : BankWord n M p) :
    let y := jointSolve σ A α o N hr hp M p u old
    y.1 = z ∧ y.2 ≤ jointBudget σ A α o N r M p c (Fintype.card I) := by
  let a := prepareHost A α o N M p
  let D := max 1 a.divisor
  let B := WordSieve.bound n M p
  let t := Radix.requests B
  let qs := (σ.run D t).1
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  have h := Radix.certified σ D B (Nat.lt_of_succ_le (le_max_left _ _))
  obtain ⟨hl,hc,hs,hg,hb⟩ := hostScreen σ A α o N hr hp M p
  have ht : qs.length = t := hl
  have hk : qs.prod < 2^k := by
    have hv := Radix.PrimeTape.product_bits qs hb
    rw [ht] at hv
    exact hv.trans_le (Nat.pow_le_pow_right (by decide)
      (Radix.PrimeTape.Shift.parameters n M p).2.2)
  let addr := ramWidth n (depth o) α
  let w := word n (Arena.entries N)
  let f := hostFeed o w addr M p u a
  have hf (q : ℕ) (hm : q ∈ qs) (hq : q.Prime) :
      Radix.Joint.Good (fun mem : Mem => mem.size = a.seed.size) f z
        (opening n b w addr r (depth o)) (inputTraffic n b M p addr+c) ⟨q,hq⟩ :=
    hostFeed_good A α o N hr hp M p hu q hq (hb q hm) (hg q hm)
  have hw : (fun mem : Mem => mem.size = a.seed.size) a.seed := rfl
  obtain ⟨he,hy⟩ := Radix.Joint.run_spec (ok := fun mem : Mem => mem.size = a.seed.size)
    (w := a.seed) (b := b) (k := k) (B := B) (f := f) hw hz hc hs hk h hb ht hf old
  have ha := (prepareHost_spec A α o N hr hp M p).2.2.2.2.2.2
  have hd : (σ.run D t).2 =
      (σ.run (divisors (depth o) o.vertices (boards 0 o (restore n (Arena.compile o N)))) t).2 :=
    congrArg (fun x => (σ.run x t).2) (hostDivisor A α o N hr hp M p)
  exact ⟨he,Nat.add_le_add (Nat.add_le_add ha hd.le) hy⟩

/-- Common terms saved for each coordinate beyond the first. -/
def sharedFee (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p : ℕ) :=
  let d := depth o
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  let t := Radix.requests (WordSieve.bound n M p)
  let H := opening n b (word n (Arena.entries N)) (ramWidth n d α) r d
  hostBudget A α o N r M p + (σ.run D t).2 +
    (t*H + t*Radix.Joint.netFee b k + Radix.PrimeTape.Shift.units b 0 t + k + t*(2*k))

private theorem compare_fees (P S b k t H T c J s : ℕ)
    (hk : 2*b+1 ≤ k) (hu : 5*Radix.PrimeTape.Shift.units b k t ≤ max 1 t * Radix.fee b k) :
    P+S+Radix.Joint.limit b k t H (T+c) (s+1) +
      s*(P+S+(t*H+t*Radix.Joint.netFee b k+Radix.PrimeTape.Shift.units b 0 t+k+t*(2*k))) ≤
    (s+1)*(P+(t*(H+T+c)+(t*Radix.fee b k+k+S)+J)-J+(max 1 t * Radix.fee b k)/5) := by
  have h : P+S+(t*(H+(T+c))+(t*Radix.fee b k+k)+Radix.PrimeTape.Shift.units b k t) ≤
      P+(t*(H+T+c)+(t*Radix.fee b k+k+S)+J)-J+(max 1 t * Radix.fee b k)/5 := by
    rw [Nat.add_assoc H T c]
    omega
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (s+1) h)
  rw [Nat.mul_add (s+1) (P+S),Radix.Joint.limit_saving b k t H (T+c) s hk]
  ring

theorem jointBudget_le (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c s : ℕ) :
    jointBudget σ A α o N r M p c (s+1) + s*sharedFee σ A α o N r M p ≤
      (s+1)*shiftBudget σ A α o N r M p c := by
  obtain ⟨hb,hk,hl⟩ := Radix.PrimeTape.Shift.parameters n M p
  unfold jointBudget sharedFee shiftBudget budget setupColumns
  exact compare_fees _ _ _ _ _ _ _ _ _ _ hk (Radix.PrimeTape.Shift.fifth hb hk hl)

end DyadicRank.Cache.Slots.Deferred.Direct
