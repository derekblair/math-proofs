import MathProofs.DyadicRank.StoredRamRank

/-! The pair program evaluates the polynomial even in characteristics
excluded by a chosen host factorisation. Use only the unit divisor
when supplying its prime bank. -/
noncomputable section
namespace DyadicRank.StoredRam
open StoredDag (program program_eq simple_sites)
open StoredJet (Site)
open Tape (stacked stacked_spec jet mark profile_entry)
open Tape.Formula (initial slot all_eq)
open Sieve.Pinned (entry circuit all_entries weights Rows primeWidth InitialBank
  recoverFeed recoverFeed_spec conversion feedLimit)
open WordSieve (bound)
variable {n p M L : ℕ} {N : Fin n → List (Fin n)}

theorem direct_correct (q : ℕ) (N : Fin n → List (Fin n)) (w : Rows n p) :
    Correct q N (program (circuit N p)) w := by
  let P := program (circuit N p)
  let x := weights (ZMod q) w
  let u := initial P.k x
  let j := slot (Site n p) P.k 0
  intro i
  have he : jet u (mark u (.inl i)) = initial P.k (jet x (mark x i)) := by
    funext k
    cases k <;> apply TrivSqZeroExt.ext <;> simp [u,initial,jet,mark]
  change u (.inl i) * (stacked j P.code u).2.1 (.inl i) = _
  rw [(stacked_spec _ _ _).2.1,profile_entry,he]
  have hv := all_entries (R := ZMod q) N w i.1 i.2
  rw [all_eq] at hv
  exact (congrArg (fun z : DualNumber (ZMod q) => z.snd)
    (program_eq (circuit N p) (jet x (mark x i)))).trans hv

def direct (σ : PrimeTable.Screening) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : InitialBank (bound n M p)) :=
  let b := primeWidth (bound n M p)
  recoverFeed σ M (feed b M (program (circuit N p)) w) () old

def directLimit (σ : PrimeTable.Screening) (n M p L : ℕ) :=
  let b := primeWidth (bound n M p)
  feedLimit σ n M p (common n p b L) (conversion b M+each n p b L)

set_option maxHeartbeats 1000000 in
theorem direct_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hl : StoredDag.budget N p ≤ L) (old : InitialBank (bound n M p)) :
    let y := direct σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ directLimit σ n M p L := by
  let b := primeWidth (bound n M p)
  let P := program (circuit N p)
  have h := recoverFeed_spec σ o N hn M w hm hw old (ok := fun _ : Unit => True)
    (u := ()) (f := feed b M P w) (H := opening b P) (C := conversion b M+readCost b P)
    trivial (fun q hq => good_correct w hw q hq (direct_correct q.val N w) (simple_sites N p))
  obtain ⟨ha,hc⟩ := ports b hl
  refine ⟨h.1,h.2.trans ?_⟩
  dsimp only [directLimit,feedLimit,Radix.Joint.limit,b,P]
  gcongr

end DyadicRank.StoredRam
