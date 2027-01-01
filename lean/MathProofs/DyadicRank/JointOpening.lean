import MathProofs.DyadicRank.DirectStream
import MathProofs.DyadicRank.JointRecovery

/-! All queries in a round read the same freshly opened hierarchy.
The next round inherits the workspace only after that round's queries.
Each query still pays for its own input rows and field computation. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Shared.Ram (Mem)
variable {I : Type} {n r : ℕ}

def Answers (o : Order (Fin n)) (N : Input n) (r b : ℕ)
    (u : I → StoreQuery o) (z : I → ℤ) (c : ℕ) : Prop :=
  ∀ i q (hp : Nat.Prime q), q ≤ 2^b →
    ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
    Holds (edge (ZMod q) N) (depth o) o.vertices t →
    (u i q hp t).1 = (z i : ZMod q).val ∧ (u i q hp t).2 ≤ c

def hostFeed (o : Order (Fin n)) (w addr M p : ℕ) (u : I → StoreQuery o)
    (a : HostStage o) : Radix.Joint.Feed I Mem :=
  fun q mem =>
    let b := WordSieve.bits n M p
    let x := liveOpen (MomentGrid.bits (side n) b) q.val w addr a.image a.counts a.directory mem
    let atPoint := fun i =>
      let y := u i q.val q.property x.1.1
      (y.1,inputTraffic n b M p addr + y.2)
    ⟨atPoint,x.1.2,x.2⟩

theorem hostDivisor (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (M p : ℕ) :
    max 1 (prepareHost A α o N M p).divisor =
      divisors (depth o) o.vertices (boards 0 o (restore n (Arena.compile o N))) := by
  rw [(prepareHost_spec A α o N hr hp M p).1]
  exact max_eq_right (capture_bounds 0 (compiled o N).1.tree).1

set_option maxHeartbeats 1000000 in
theorem hostFeed_good (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) {u : I → StoreQuery o} {z : I → ℤ} {c : ℕ}
    (hu : Answers o N r (WordSieve.bits n M p) u z c)
    (q : ℕ) (hq : q.Prime) (hb : q ≤ 2^WordSieve.bits n M p)
    (hg : q.Coprime (max 1 (prepareHost A α o N M p).divisor)) :
    let a := prepareHost A α o N M p
    let w := word n (Arena.entries N)
    let d := depth o
    let addr := ramWidth n d α
    let b := WordSieve.bits n M p
    Radix.Joint.Good (fun mem : Mem => mem.size = a.seed.size) (hostFeed o w addr M p u a)
      z (opening n b w addr r d) (inputTraffic n b M p addr + c) ⟨q,hq⟩ := by
  intro a w d addr b mem hmem
  let : Fact q.Prime := ⟨hq⟩
  have e := (compiled o N).1
  rw [hostDivisor A α o N hr hp M p] at hg
  obtain ⟨_,ev,ec,ed,hl,_,_⟩ := prepareHost_spec A α o N hr hp M p
  obtain ⟨he,hs⟩ := liveOpen_eq e (MomentGrid.bits (side n) b) q w addr mem
    (hl.trans_eq hmem.symm)
  obtain ⟨hh,hf,ht⟩ := modelOpen_spec e hb w addr hr hg
  simp only [hostFeed,a,ev,ec,ed]
  dsimp only [addr,d,b] at he
  rw [he]
  refine ⟨hs.trans hmem,ht,fun i => ?_⟩
  obtain ⟨hv,hc⟩ := hu i q hq hb _ hf hh
  exact ⟨hv,Nat.add_le_add_left hc _⟩

/-- One exclusion product works for every family, also the empty one. -/
theorem hostScreen (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (M p : ℕ) :
    let D := max 1 (prepareHost A α o N M p).divisor
    let B := WordSieve.bound n M p
    let t := Radix.requests B
    let qs := (σ.run D t).1
    qs.length = t ∧ qs.Pairwise Nat.Coprime ∧ 2*B < qs.prod ∧
      (∀ q ∈ qs, q.Coprime D) ∧ (∀ q ∈ qs, q ≤ 2^WordSieve.bits n M p) := by
  let v := restore n (Arena.compile o N)
  let D := divisors (depth o) o.vertices (boards 0 o v)
  have e := (compiled o N).1
  have hd : 0 < D := (capture_bounds 0 e.tree).1
  obtain ⟨hl,hc,hg,hs⟩ := moduli_spec D (WordSieve.bound n M p) hd
  dsimp only
  rw [hostDivisor A α o N hr hp M p,(σ.spec _ _).1]
  refine ⟨hl,hc,hs,fun q h => (hg q h).2,fun q h => ?_⟩
  exact (Nat.le_pow_clog (by decide : 1 < 2) q).trans
    (Nat.pow_le_pow_right (by decide) (screened_width 0 e M p q h))

end DyadicRank.Cache.Slots.Deferred.Direct
