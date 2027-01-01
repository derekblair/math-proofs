import MathProofs.DyadicRank.StoredRetainedVisit

/-! Emit the legal simple program with all numerical inputs fixed
except the role weights. The bound includes the two output gates. -/
noncomputable section
namespace DyadicRank.StoredRetained
open Finset StoredNet
open StoredJet (Site Program)
open MomentLocal (quota)
variable {n p q b r : ℕ} [Fact q.Prime]

def emit (p b : ℕ) (o : Order (Fin n)) (N : Route.Input n)
    (A : Hier.Store (Fin n) (ZMod q) (depth o)) : Program n p :=
  program (assemble q b N (depth o) A o.vertices 0 (fun _ => []))

set_option maxHeartbeats 1800000 in
theorem emitted (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (o : Order (Fin n)) (N : Route.Input n)
    (A : Hier.Store (Fin n) (ZMod q) (depth o))
    (ha : Hier.Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices A)
    (hf : Hier.Fits r (depth o) A) :
    let P := emit p b o N A
    let L := quota n (Arena.entries N) r p * allowance n p b
    (∀ v : Site n p → Coeff q, StoredSynth.result P v = rect (terms N v) univ univ) ∧
      Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L := by
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by
    rw [Nat.succ_mul (depth o+1)]
    omega
  obtain ⟨hv,hc,he⟩ := visit_store hq ho hp (by omega : 1 ≤ (depth o+2)*r)
    N (depth o) A o.vertices 0 (fun _ => []) o.nodup (Nat.le_pow_clog (by decide) _) ha hf hd
    (fun _ _ _ h => (List.not_mem_nil h).elim)
  have hl := (Nat.add_le_add_right hc 2).trans (root_price o N b hr hp)
  obtain ⟨_,hs,hlen,hk⟩ := program_spec _ hv 0
  refine ⟨?_,hs,hlen.trans_le hl,hk.trans_le ((Nat.le_succ _).trans hl)⟩
  intro v
  have ht : StoredBuild.Outside N v o.vertices.toFinset 0 (fun _ => []) := by
    rw [o.covers]
    intro z
    refine ⟨le_rfl,?_⟩
    intro x _ y _
    simp [Hier.entry,StoredBuild.readCols,StoredBuild.walk]
  have hx := he v ht
  rw [o.covers] at hx
  have hw := (program_spec _ hv v).1 (Tape.Formula.initial _ v) (fun _ => rfl)
  exact hw.2.trans hx

theorem independent (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (o : Order (Fin n)) (N : Route.Input n)
    (hn : ∀ x, x ∉ N x) (A : Hier.Store (Fin n) (ZMod q) (depth o))
    (ha : Hier.Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices A)
    (hf : Hier.Fits r (depth o) A) :
    StoredBuild.Independent N (quota n (Arena.entries N) r p * allowance n p b) q
      (emit p b o N A) := by
  obtain ⟨he,hs⟩ := emitted hq ho hr hp o N A ha hf
  exact ⟨fun v => (he v).trans (terms_eq hn v),hs⟩

end DyadicRank.StoredRetained
