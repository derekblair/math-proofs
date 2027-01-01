import MathProofs.DyadicRank.StoredOffsetCost

/-! Close the offset producer with the same single stop and the same
dirty initial bank. Reserve a word for each live offset. This counts
offset arithmetic separately from source writing and padded port maps. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Arena (narrow)
open Batch (bits)
open StoredJet (Program)
open StoredSink (Driver State finish prepare)
open StoredSink.Links (layers)
open StoredNumber (width)
open StoredSource (capacity)
open MomentLocal (quota)
open StoredNet (coefficient)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {P : Program n p} {N : Route.Input n}

def Tree.close (v : Tree P) (L : ℕ) (d : Bank) : State (L+1) :=
  let A := bits (capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  finish A (width n p P.k) (v.run A (root P.k) x)

theorem Tree.close_eq (v : Tree P) (L : ℕ) (d : Bank) :
    v.close L d = prepare L P d := by
  dsimp only [close]
  rw [v.sound,root_eq,Driver.move_id]
  rfl

theorem reduce_eq (a : Fin n) {R : Program (n+n) p} (v : Driver R.code) (L : ℕ) (d : Bank) :
    (reduce a v).val.close L d = Driver.close L (P := StoredPad.reduce a R) (Driver.reduce a v) d :=
  (Tree.close_eq _ _ _).trans (Driver.close_eq _ _ _).symm

def family (o : Order (Fin n)) (N : Route.Input n) (p b : ℕ) (q : Entry) :
    Built (StoredNet.family o N p b q) (layers p) := by
  rw [StoredNet.family_eq]
  by_cases h : 0 < n
  · rw [StoredPad.family,dite_eq_left h]
    exact reduce ⟨0,h⟩
      (StoredSink.Circuit.builder (StoredPad.order o) (StoredPad.hostList N ⟨0,h⟩) p b q)
  · rw [StoredPad.family,dite_eq_right h]
    exact ⟨.leaf (Driver.empty n p),layers_pos p⟩

theorem family_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * coefficient n p b
    let k := (StoredNet.family o N p b q).k
    let v := (family o N p b q).val
    let u := v.close L d
    u = StoredSink.wrapped o N p b L q d ∧
      v.peak*bits k ≤ layers p*bits L ∧
      u.cost + v.cost (root k) ≤ StoredSink.price n p L + allowance L := by
  intro L k v u
  obtain ⟨⟨_,_,hl,hk⟩,_⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  have hb : bits k ≤ bits L := Batch.bits_mono ((Nat.le_succ _).trans hk)
  have ht : u.cost ≤ StoredSink.price n p L := by
    dsimp only [u]
    rw [v.close_eq,(StoredSink.prepare_eq _ hl hk d).2.2]
    exact StoredSink.fee_le _ hl hk
  exact ⟨(v.close_eq L d).trans (StoredSink.wrapped_eq o N p b L q d).symm,
    Nat.mul_le_mul (family o N p b q).property hb,Nat.add_le_add ht (v.cost_le hl hk)⟩

end DyadicRank.StoredOffset
