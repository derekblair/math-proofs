import MathProofs.DyadicRank.StoredOffsetSlots

/-! Each internal node writes one offset and reads it once per
child. The transfer count charges the bits in these words. It
excludes address generation, allocation and the return control. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Batch (bits)
open Arena (narrow)
open StoredJet (Program)
open StoredSink (State finish)
open StoredSink.Links (layers)
open MomentLocal (quota)
open StoredNet (coefficient)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {P : Program n p} {N : Route.Input n}

def Tree.transfers : {P : Program n p} → Tree P → ℕ
  | _, .leaf _ => 0
  | _, .plus l r => l.transfers+r.transfers+3
  | _, .minus l => l.transfers+2

theorem Tree.transfers_le (v : Tree P) : v.transfers ≤ 3*P.code.length := by
  induction v with
  | leaf _ => exact Nat.zero_le _
  | plus l r hl hr =>
    simp only [transfers,StoredPad.plus,List.length_append,StoredBuild.Block.move,List.length_map,
      List.length_singleton]
    omega
  | minus l hl =>
    simp only [transfers,StoredPad.minus,List.length_append,StoredBuild.Block.move,List.length_map,
      List.length_cons,List.length_nil]
    omega

def write (v : Built P (layers p)) (L : ℕ) (d : Bank) (s : Stack P.k (layers p)) :
    State (L+1) × Stack P.k (layers p) :=
  let A := bits (StoredSource.capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let z := v.val.stack A (root P.k) x s 0 ((Nat.zero_add _).trans_le v.property)
  (finish A (StoredNumber.width n p P.k) z.val.1,z.val.2)

theorem write_eq (v : Built P (layers p)) (L : ℕ) (d : Bank) (s : Stack P.k (layers p)) :
    (write v L d s).1 = v.val.close L d := by
  let A := bits (StoredSource.capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let z := v.val.stack A (root P.k) x s 0 ((Nat.zero_add _).trans_le v.property)
  exact congrArg (finish A (StoredNumber.width n p P.k)) z.property.1

theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * coefficient n p b
    let k := (StoredNet.family o N p b q).k
    let v := family o N p b q
    ∀ s : Stack k (layers p),
      let u := (write v L d s).1
      u = StoredSink.wrapped o N p b L q d ∧ layers p*bits k ≤ layers p*bits L ∧
        u.cost + v.val.cost (root k) + v.val.transfers*bits k ≤
          StoredSink.price n p L + allowance L + 3*L*bits L := by
  intro L k v s
  obtain ⟨⟨_,_,hl,hk⟩,_⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  obtain ⟨he,_,hc⟩ := family_spec o hn hr hp ha q hq ho d
  have hb : bits k ≤ bits L := Batch.bits_mono ((Nat.le_succ _).trans hk)
  dsimp only
  rw [write_eq]
  exact ⟨he,Nat.mul_le_mul_left _ hb,Nat.add_le_add hc
    (Nat.mul_le_mul (v.val.transfers_le.trans (Nat.mul_le_mul_left _ hl)) hb)⟩

end DyadicRank.StoredOffset
