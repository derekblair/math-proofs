import MathProofs.DyadicRank.StoredRetainedPrice

/-! Count one complete pass over the primes. These columns concern
bit probes in the archive bank and word accesses to the version array.
They can be applied to both a sizing pass and a later emission pass. -/
noncomputable section
namespace DyadicRank.StoredRetained.Input
open StoredBit
open StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained (budget)
open StoredBody (width)
variable {s : Shape} (x : Input s.n) {r q : ℕ}

def names (q : ℕ) := (Lower.build q (x.selected (s := s) q)).accesses+1

def nameBound (r : ℕ) := width s.p s.n+4*x.limit r s.p s.digits+1

theorem costs_at (h : x.Valid r s.digits) (hp : 3 ≤ s.p) (hq : q ∈ s.screened) :
    (x.front q).probes ≤ budget s.n x.e x.base x.w r ∧
      x.names (s := s) q ≤ x.nameBound (s := s) r := by
  obtain ⟨ha,hg,hb⟩ := s.screened_fit hq
  letI : Fact q.Prime := ⟨ha⟩
  obtain ⟨hf,hl,hk,_⟩ := x.compile_spec h hp hb.le (odd hg) (fun _ => 0)
  refine ⟨hf,?_⟩
  rw [names,selected,dite_eq_left ha]
  refine (Lower.plan_size q x.a (x.compile s.p s.digits q)).2.2.2.trans ?_
  exact (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add_left hk (width s.p s.n))
    (Nat.mul_le_mul_left 3 hl))).trans_eq (by unfold nameBound; ring)

theorem sum_bound (f : ℕ → ℕ) (C : ℕ) (hf : ∀ q ∈ s.screened, f q ≤ C) :
    (s.screened.map f).sum ≤ s.count*C := by
  have aux (qs : List ℕ) (h : ∀ q ∈ qs, q ∈ s.screened) :
      (qs.map f).sum ≤ qs.length*C := by
    induction qs with
    | nil => exact Nat.zero_le _
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_)]
      exact Nat.add_le_add (hf q (h q List.mem_cons_self))
        (ih fun i hi => h i (List.mem_cons_of_mem q hi))
  exact (aux s.screened fun _ hi => hi).trans_eq (by rw [s.screened_length])

def probes (s : Shape) (x : Input s.n) := (s.screened.map fun q => (x.front q).probes).sum

theorem pass_cost (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    probes s x ≤ s.count*budget s.n x.e x.base x.w r ∧
    (s.screened.map (x.names (s := s))).sum ≤ s.count*x.nameBound (s := s) r :=
  ⟨sum_bound (s := s) _ _ fun _ hq => (x.costs_at h hp hq).1,
    sum_bound (s := s) _ _ fun _ hq => (x.costs_at h hp hq).2⟩

end DyadicRank.StoredRetained.Input
