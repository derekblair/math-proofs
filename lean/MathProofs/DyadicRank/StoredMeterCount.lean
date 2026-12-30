import MathProofs.DyadicRank.StoredDispatchOpen
import MathProofs.DyadicRank.StoredBuildVisits

/-! Count binary probes by the two actual modular ranks. At one level,
a vertex contributes on the source shore once and the target shore
once. The count therefore needs no term in the number of edges. -/
noncomputable section
namespace DyadicRank.StoredMeter
open Route (Input)
open StoredPivot (strip)
open StoredDispatch (probes)
variable {n q r : ℕ} [Fact q.Prime]

def pairs (q : ℕ) [Fact q.Prime] (N : Input n) (s t : Finset (Fin n)) :=
  probes s.card t.card (strip (ZMod q) N s t).length

theorem pairs_eq (N : Input n) (s t : Finset (Fin n)) :
    let R := Sparse.support N s t
    let u := (StoredPivot.plan (ZMod q) R).ids
    pairs q N s t = StoredStream.probes q R u + t.card*u.card := by
  simp only [pairs,strip,List.length_map,StoredPivot.order_length,Fintype.card_coe]
  exact StoredDispatch.probes_eq N s t

theorem probes_mono {i : ℕ} (v w : ℕ) (hi : i ≤ r) :
    probes v w i ≤ probes v w r :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi (Nat.succ_le_succ hi)))
    (Nat.mul_le_mul_left _ hi)

theorem both_le (N : Input n) (s t : Finset (Fin n))
    (hs : StoredCut.rank N s t ≤ r) (ht : StoredCut.rank N t s ≤ r) :
    pairs q N s t + pairs q N t s ≤ (s.card+t.card)*r*(r+2) := by
  have hi := (StoredPivot.strip_spec (q := q) N s t).1.trans hs
  have hj := (StoredPivot.strip_spec (q := q) N t s).1.trans ht
  refine (Nat.add_le_add (probes_mono _ _ hi) (probes_mono _ _ hj)).trans_eq ?_
  unfold probes
  ring

def requests (q : ℕ) [Fact q.Prime] (N : Input n) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | h+1, vs =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    requests q N h (left vs) + requests q N h (right vs) +
      (pairs q N s t + pairs q N t s)

theorem requests_le (N : Input n) (h : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (ha : bounded (Sparse.host N) r h vs) :
    requests q N h vs ≤ vs.toFinset.card*h*r*(r+2) := by
  induction h generalizing vs with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    obtain ⟨hs,ht,hl,hu⟩ := Sparse.split_bounds ha
    obtain ⟨nl,nu,hj⟩ := shores hn
    rw [requests]
    refine (Nat.add_le_add (Nat.add_le_add (ih _ nl hl) (ih _ nu hu))
      (both_le N _ _ hs ht)).trans_eq ?_
    rw [← Sparse.partition vs,Finset.card_union_of_disjoint hj]
    ring

def masks (n e h p r : ℕ) := 4*h*(n+2*e)*(p*((h+1)*r+1))

theorem masks_le (o : Order (Fin n)) (N : Input n) (p : ℕ)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    StoredBuild.visits q N (StoredBuild.prepare N).1 p (depth o) o.vertices 0 ≤
      masks n (Arena.entries N) (depth o) p r := by
  have h := StoredBuild.visits_bound (q := q) N (StoredBuild.prepare N).1 p _ _ 0
    o.nodup ha (D := (depth o+1)*r+1) (by simp)
  rw [o.covers] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (StoredBuild.width_le N)))

end DyadicRank.StoredMeter
