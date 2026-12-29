import MathProofs.DyadicRank.StoredTrafficInput

/-! Charge a full input sweep to initialize the primal file. Scaling
rereads each original weight from the immutable input, so no retained
residue vector is needed. The sum is a meter, not a third sweep. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Batch (bits)
open Radix.Joint (Feed)
open Radix.PrimeTape (Entry)
open StoredJet (Site)
open StoredSource (capacity)
open StoredBatch.Packed (space)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open Tape.Formula (File slot)
open Sieve.Pinned (Rows convertWeight convertWeight_spec conversion)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M l : ℕ} {u : Bank}

def opening (l n M p b : ℕ) := (2+p)*n*(conversion b M + fetch l n M p b)

def feed (n p b M L m k l : ℕ) (u src : Bank) : Feed (Site n p) (Bank × Bank) :=
  fun q d =>
    let D := bits (capacity n p L)
    let A := bits (StoredFile.capacity n p b L)
    let B := bits (space n p b L)
    let x : File (Site n p) k → ℕ := Sum.elim (fun i => (load l M b q.val u i).1) (fun _ => 0)
    let y := StoredOnce.execute D m A 0 b q.val B 0 (slot (Site n p) k 0) x src d.1 d.2
    let point := fun i : Site n p =>
      let v := StoredFile.read A 0 b y.1 (Sum.inl i : File (Site n p) k)
      let z := load l M b q.val u i
      let t := Bits.times b q.val z.1 b v.1
      (t.1,z.2+(2*transfer (addrBits (File (Site n p) k)) b+t.2)+v.2)
    ⟨point,y.2.2 + ∑ i : Site n p, (load l M b q.val u i).2,(y.1,y.2.1)⟩

set_option maxHeartbeats 1200000 in
theorem feed_eq (w : Rows n p) (hw : ∀ j, Sieve.small M (w j)) (hi : Image l M w u)
    (q : Entry) (hq : q.val ≤ 2^b) (L m k : ℕ) (src : Bank) (d : Bank × Bank) :
    let x := feed n p b M L m k l u src q d
    let y := StoredOnce.feed b M L m k w src q d
    x.work = y.work ∧ x.opening = y.opening+opening l n M p b ∧
      ∀ i, x.point i = ((y.point i).1,(y.point i).2+fetch l n M p b) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hl := load_eq hq w hw hi
  have hs : (∑ i : Site n p, (load l M b q.val u i).2) = opening l n M p b := by
    have hc : Fintype.card (Site n p) = (2+p)*n := by
      simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
        Fintype.card_fin,Fintype.card_bool]
    simp only [hl,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,opening,hc]
  have hv (i : Site n p) :
      (load l M b q.val u i).1 = (convertWeight b q.val M w i).1 := congrArg Prod.fst (hl i)
  have ht (i : Site n p) :
      (load l M b q.val u i).2 = (convertWeight b q.val M w i).2 + fetch l n M p b := by
    rw [hl,convertWeight_spec hq w hw i]
  have join (a b c d : ℕ) : a+d+b+c = a+b+c+d := by omega
  dsimp only [feed,StoredOnce.feed]
  rw [hs]
  refine ⟨?_,?_,fun i => ?_⟩
  · simp only [hv]
  · simp only [hv]
  · simp only [hv,ht]
    <;> exact Prod.ext rfl (join _ _ _ _)

end DyadicRank.StoredTraffic
