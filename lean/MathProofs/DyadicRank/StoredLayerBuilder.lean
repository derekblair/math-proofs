import MathProofs.DyadicRank.StoredLayerCompile

/-! Start at scratch one and feed the final base straight into
the copy to slot zero. The ordinary source image and stop are
unchanged. Add the wiring fee to the actual writer fee. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Arena (narrow)
open Batch (bits)
open StoredJet (Site)
open StoredNet (Net program builder allowance)
open StoredSink (State send finish drain prepare price)
open StoredNumber (Reg width translated)
open StoredSource (capacity Saved)
open Tape.Formula (slot)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open MomentLocal (quota)
variable {n p b r : ℕ} {a : Net (Site n p) Unit} {N : Route.Input n}

def issue (L : ℕ) (v : Flow a (4*a.cost)) (d : Bank) :=
  let A := bits (capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let y := v.pass A 1 (Sum.inl : Site n p → Reg n p a.cost) x (Nat.add_comm 1 a.cost).le
  let i := slot (Site n p) a.cost 0
  let j := slot (Site n p) a.cost y.val.base
  (finish A (width n p a.cost) (send A i (.mul i j) (send A i (.const 1) y.val.sink)),y.val.fee)

set_option maxHeartbeats 1400000 in
theorem issue_spec (L : ℕ) (v : Flow a (4*a.cost)) (d : Bank) :
    (issue L v d).1 = prepare L (program a) d ∧
      (issue L v d).2 ≤ 5*a.cost*flowRate a.cost := by
  let A := bits (capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let y := v.pass A 1 (Sum.inl : Site n p → Reg n p a.cost) x (Nat.add_comm 1 a.cost).le
  have he : y.val.base = 1+a.pos () := y.property.names ()
  constructor
  · let i := slot (Site n p) a.cost 0
    let j := slot (Site n p) a.cost (1+a.pos ())
    change finish A (width n p a.cost)
      (send A i (.mul i (slot (Site n p) a.cost y.val.base)) (send A i (.const 1) y.val.sink)) =
      finish A (width n p a.cost) (drain A (a.emit a.cost 1 Sum.inl (StoredPad.copyOut i j)) x)
    rw [he,y.property.sound]
    rfl
  · exact y.property.budget.trans_eq (by rw [show a.cost+4*a.cost = 5*a.cost by omega])

def field (o : Order (Fin n)) (N : Route.Input n) (p b L : ℕ)
    (q : Radix.PrimeTape.Entry) (d : Bank) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  issue L (compileFlow (p := p) q.val b N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])) d

theorem field_eq (o : Order (Fin n)) (N : Route.Input n) (p b L : ℕ)
    (q : Radix.PrimeTape.Entry) (d : Bank) :
    let P := builder n p b o N q
    let z := field o N p b L q d
    z.1 = prepare L P d ∧ z.2 ≤ 5*P.k*flowRate P.k := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  exact issue_spec L (compileFlow (p := p) q.val b N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])) d

theorem field_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (q : Radix.PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * allowance n p b
    let P := builder n p b o N q
    let z := field o N p b L q d
    let m := P.code.length+1
    capacity n p L ≤ d.size →
      Window 0 (0+m*StoredSource.width (width n p P.k)) d z.1.bank ∧
      Saved 0 m z.1.bank 0 (translated P).code ∧ z.1.pos.val = m ∧
      z.1.cost+z.2 ≤ price n p L+5*L*(2*bits L+7) := by
  obtain ⟨_,_,hl,hk⟩ := StoredNet.supplies n b hr hp o N hn ha q hq ho
  intro L P z m hd
  obtain ⟨he,hf⟩ := field_eq o N p b L q d
  obtain ⟨hw,hs,hp',hc⟩ := StoredSink.prepare_spec P hl hk hd
  have hP : P.k+1 ≤ L := hk
  have hr' : flowRate P.k ≤ 2*bits L+7 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Batch.bits_mono hP)) 7
  dsimp only [z]
  rw [he]
  exact ⟨hw,hs,hp',Nat.add_le_add hc (hf.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5 ((Nat.le_succ _).trans hP)) hr'))⟩

end DyadicRank.StoredLayer
