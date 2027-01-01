import MathProofs.DyadicRank.StoredTransitField

/-! Hand the retired local bank to the two sweeps. The guards
complete the definition off the domain of the delivery theorem.
No clearing step occurs between compilation and staging. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Radix
open StoredJet (Site)
open StoredSource (ready)
open StoredPhysical (overhead query)
open StoredSink (prepare_spec price)
open StoredTraffic (Image)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r M l : ℕ} {N : Route.Input n} {u : Bank}

def feed (o : Order (Fin n)) (h : 0 < n) (hn : ∀ i, i ∉ N i) (hp : 3 ≤ p)
    (hr : 1 ≤ r) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (b M l : ℕ) (u : Bank) : Joint.Feed (Site n p) (Bank × Bank × Bank) :=
  fun q d =>
    let L := limit N p b r
    if ht : q.val ≤ 2^b ∧ (16 : ZMod q.val) ≠ 0 ∧
        StoredBatch.Packed.space n p b L ≤ d.2.2.size then
      let v := (field o h hn hp hr ha q ht.1 ht.2.1 d.1 d.2.2 ht.2.2).val
      let y := StoredPhysical.feed n p b M L v.source.pos.val v.last l u v.source.bank
        q (d.2.1,v.frames)
      ⟨y.point,y.opening+(v.source.cost+v.extra),(v.source.bank,y.work)⟩
    else ⟨fun _ => (0,0),0,d⟩

set_option maxHeartbeats 2400000 in
theorem good (o : Order (Fin n)) (h : 0 < n) (hn : ∀ i, i ∉ N i) (hp : 3 ≤ p)
    (hr : 1 ≤ r) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (w : Rows n p) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) :
    let L := limit N p b r
    Joint.Good (ready n p b L) (feed o h hn hp hr ha b M l u)
      (fun i => entry N w i.1 i.2)
      (overhead l n M p b L (price n p L+allowance n p L)) (query l n M p b L) q := by
  intro L d hd
  have ht : q.val ≤ 2^b ∧ (16 : ZMod q.val) ≠ 0 ∧
      StoredBatch.Packed.space n p b L ≤ d.2.2.size := ⟨hq,ho,hd.2.2⟩
  let z := field o h hn hp hr ha q hq ho d.1 d.2.2 hd.2.2
  obtain ⟨Q,hQ,he,hf,hk,hc⟩ := z.property
  obtain ⟨hx,hs,hm,hcost⟩ := prepare_spec Q hQ.2.2.1 hQ.2.2.2 hd.1
  have hy : StoredFile.ready n p b L (d.2.1,z.val.frames) :=
    ⟨hd.2.1,hd.2.2.trans_eq hf.symm⟩
  obtain ⟨hd',hb,hi'⟩ := StoredPhysical.good (N := N) (L := L) (P := Q)
    w hw hi hs q hq hQ (d.2.1,z.val.frames) hy
  dsimp only [feed]
  rw [dite_eq_left ht]
  dsimp only
  rw [he,hm,hk]
  exact ⟨⟨hd.1.trans_eq hx.size.symm,hd'⟩,Nat.add_le_add hb (Nat.add_le_add hcost hc),hi'⟩

end DyadicRank.StoredTransit
