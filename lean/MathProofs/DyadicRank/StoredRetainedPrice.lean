import MathProofs.DyadicRank.StoredRetainedSigned
import MathProofs.DyadicRank.StoredBodyScanPrice

/-! The measured maximum bounds every installation, both sweeps
and reduction. Sum over varying prime programs without assuming that
a prime preserves the rational ranks. -/
noncomputable section
namespace DyadicRank.StoredRetained.Input
open StoredBit StoredLift
open StoredBody (moves copies wide finish finish_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} (x : Input s.n) {r q : ℕ} (z : Pattern.Weight s.p s.n)

def perPrime := (1+6*s.p.factorial)*x.reserve (s := s)+StoredBody.copies s.p s.n

def fields (q : ℕ) :=
  (partitions s.p).length * (6*(Stream.records (instanceAt (x.family (s := s)) q).body).length)

theorem moves_le (h : x.Valid r s.digits) (hp : 3 ≤ s.p) (hq : q ∈ s.screened) :
    moves (instanceAt (x.family (s := s)) q) (weights q z) (x.allocate (s := s))
      (x.word (s := s)) + x.fields (s := s) q ≤ x.perPrime (s := s) := by
  let : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  let c := instanceAt (x.family (s := s)) q
  let v := weights q z
  let b := x.allocate (s := s)
  let w := x.word (s := s)
  have hw : q < 2^w := (s.screened_fit hq).2.2.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  obtain ⟨hs,_,hc,hb⟩ := x.certificate (s := s) z h hp q hq
  have ha := (controller c v hs b hw hc hb).2.2.2.2
  have hu := (finish_spec c v b hs hw hc hb).2.1
  have ht : moves c v b w + x.fields (s := s) q =
      StoredReuse.Machine.charge (schedule c v) b w + (finish c v b w).2 := by
    unfold StoredBody.moves StoredReuse.Machine.charge fields
    simp only [schedule,List.length_map]
    rw [Nat.add_right_comm _ (finish c v b w).2,Nat.add_assoc (4*_)]
    rfl
  exact ht.trans_le (Nat.add_le_add
    (ha.trans (Nat.mul_le_mul_left _ (x.measured hq))) hu.le)

theorem series_cost (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    let t := x.serve (s := s) z
    t.bank.size = x.reserve (s := s)*x.word (s := s) ∧
    t.transfers + (s.screened.map (x.fields (s := s))).sum ≤ s.count*x.perPrime (s := s) := by
  let f := x.family (s := s)
  let b := x.allocate (s := s)
  let w := x.word (s := s)
  have hc := x.certificate (s := s) z h hp
  obtain ⟨hs,_,ht⟩ := StoredBody.chain_eq f z b w x.G (le_max_left ..) hc s.screened (fun _ hu => hu)
  have aux (qs : List ℕ) (hq : ∀ i ∈ qs, i ∈ s.screened) :
      (qs.map fun i => moves (instanceAt f i) (weights i z) b w).sum +
        (qs.map (x.fields (s := s))).sum ≤
        qs.length*x.perPrime (s := s) := by
    induction qs with
    | nil => exact Nat.zero_le _
    | cons i qs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
        Nat.succ_mul,Nat.add_comm (qs.length*_),Nat.add_add_add_comm]
      exact Nat.add_le_add (x.moves_le z h hp (hq _ List.mem_cons_self))
        (ih fun j hj => hq j (List.mem_cons_of_mem _ hj))
  exact ⟨hs.trans (Array.size_replicate ..),(congrArg (· + (s.screened.map (x.fields (s := s))).sum) ht).trans_le
    ((aux s.screened fun _ hi => hi).trans_eq (by rw [s.screened_length]))⟩

def scanCost :=
  let t := (x.serve (s := s) z).result
  t.columns+t.accesses+((List.range ((s.p+2)*s.n+1)).map fun i =>
    (Pins.read s.radius t i).2+1).sum

theorem scan_le (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    x.scanCost (s := s) z ≤ 32*((s.p+2)*s.n+1+1)*s.precision^4 := by
  have hc := x.certificate (s := s) z h hp
  have he := StoredBody.chain_eq (x.family (s := s)) z (x.allocate (s := s)) (x.word (s := s)) x.G (le_max_left ..) hc
    s.screened (fun _ hu => hu)
  dsimp only [scanCost,serve]
  rw [he.2.1]
  exact StoredBody.scanPrice_le s _ _

end DyadicRank.StoredRetained.Input
