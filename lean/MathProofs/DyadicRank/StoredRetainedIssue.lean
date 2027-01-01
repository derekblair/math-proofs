import MathProofs.DyadicRank.StoredRetainedPassCost

/-! Save both projections of one translation together. The record
retains the modulus, the finished plan and its counters. Neither
version table nor decoded tree is an input to playback. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredLift
open StoredPad (hostList order)
open StoredNumber (layout)
open Tape.Formula (slot)

structure Issue where
  q : ℕ
  plan : Plan q
  probes : ℕ
  names : ℕ
  extent : ℕ

namespace Input
variable {s : Shape} (x : Input s.n) {r : ℕ}

def issue (q : ℕ) : Issue :=
  let u := x.front q
  let P : StoredJet.Program (s.n+s.n) s.p := if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    emit s.p s.digits (order x.o) (hostList x.G x.a) (u.data.store q (order x.o))
  else ⟨0,[]⟩
  let t := Lower.build q P
  let j := t.addr (layout (s.n+s.n) s.p P.k) (slot (StoredJet.Site (s.n+s.n) s.p) P.k 0)
  ⟨q,⟨s.n,s.p,x.a,t.body,j⟩,u.probes,t.accesses+1,t.next⟩

def issues := s.screened.map (x.issue (s := s))

theorem issue_plan (q : ℕ) :
    (x.issue (s := s) q).plan = instanceAt (x.family (s := s)) q := rfl

theorem issue_extent (q : ℕ) :
    (x.issue (s := s) q).extent = x.extent (s := s) q := by
  let P := x.selected (s := s) q
  exact (Lower.build_match P (fun _ => (0 : ZMod q)) (fun _ => 0)
    (fun _ _ => rfl)).next.symm

theorem issue_count (q : ℕ) (hq : q ∈ s.screened)
    (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    (x.issue (s := s) q).plan.body.length ≤ x.limit r s.p s.digits+1 := by
  obtain ⟨ha,hg,hb⟩ := s.screened_fit hq
  letI : Fact q.Prime := ⟨ha⟩
  rw [issue_plan,family_at]
  have hl := (x.compile_spec h hp hb.le (odd hg) (fun _ => 0)).2.1
  exact (Lower.plan_size q x.a (x.compile s.p s.digits q)).2.1.trans_le (Nat.succ_le_succ hl)

end Input
end DyadicRank.StoredRetained
