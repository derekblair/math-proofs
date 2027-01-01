import MathProofs.DyadicRank.StoredPacketsWire
import MathProofs.DyadicRank.StoredBankHeads

/-! Overwrite the terminated support rows only after the head merge.
The recovered packets supply the transform scanner on every candidate
set, including sets larger than its promised merge width. -/
noncomputable section
namespace DyadicRank.StoredPackets
open Finset
open Batch (bits lt_two_pow)
open StoredStream (sorted)
open StoredBank (Feed Supplies stage stage_spec)
open StoredPivot (scanFee)
open Sparse (support mass)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n : ℕ} {d : Bank} {l : Finset (Fin n)}

def space (n e : ℕ) := (3*e+n+1)*bits n

def capacity (N : Input n) := space n (Arena.entries N)

def rate (H n : ℕ) := StoredHead.rate H n + unitCost H n

theorem head_le (N : Input n) : StoredHead.capacity N ≤ capacity N := by
  unfold StoredHead.capacity StoredHead.space capacity space
  exact Nat.mul_le_mul_right _ (by omega)

theorem hit_space (N : Input n) (l u : Finset (Fin n)) (t : Finset l)
    (f : t → Fin n) :
    0+(packed f (packets (fun i : t => support N l u i.val))).length*bits n ≤ capacity N := by
  let R := support N l u
  have he : mass (fun i : t => R i.val) univ = mass R t :=
    sum_attach t (fun i => (R i).card)
  have hs : mass R t ≤ mass R univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have ht : mass R univ = Sparse.arcs N l u :=
    sum_attach l (fun x => ((N x).toFinset ∩ u).card)
  have ha : Sparse.arcs N l u ≤ ∑ x ∈ l, (N x).length :=
    sum_le_sum fun x _ => (card_le_card inter_subset_left).trans (N x).toFinset_card_le
  have hb : (∑ x ∈ l, (N x).length) ≤ Arena.entries N :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hm := he.trans_le (hs.trans (ht.trans_le (ha.trans hb)))
  rw [Nat.zero_add,capacity,space]
  exact Nat.mul_le_mul_right _ ((words_mass f (fun i : t => R i.val)).trans (by omega))

def batch (H : ℕ) (d : Bank) (L : l → List (Fin n)) (t : Finset l) :=
  let a := stage H d (fun i : t => L i.val)
  let b := wire H (fun i : t => i.val.val) a.1 a.2.1
  (b.1,b.2.1,a.2.2+b.2.2)

theorem batch_spec (q : ℕ) [Fact q.Prime] {N : Input n} (hd : capacity N ≤ d.size)
    (l u : Finset (Fin n)) (t : Finset l) :
    let H := bits (capacity N)
    let R := fun i : t => support N l u i.val
    let z := batch H d (sorted (support N l u)) t
    z.1 = packets R ∧ Window 0 (capacity N) d z.2.1 ∧
      z.2.2 ≤ scanFee (ZMod q) R * rate H n := by
  let R := fun i : t => support N l u i.val
  have hi : Fintype.card t ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ t).trans ((Fintype.card_coe l).le.trans
      ((card_le_univ l).trans (Fintype.card_fin n).le))
  have hc := (StoredHead.pool_space N l u t).trans (head_le N)
  obtain ⟨he,hw,ht⟩ := stage_spec q R hi (hc.trans hd) (hc.trans_lt (lt_two_pow _))
  have hf : Function.Injective (fun i : t => i.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hp := hit_space N l u t (fun i : t => i.val.val)
  obtain ⟨hx,hy,hz⟩ := wire_spec hf R ((hp.trans hd).trans_eq hw.size.symm)
    (hp.trans_lt (lt_two_pow _))
  change (stage _ d (fun i : t => sorted (support N l u) i.val)).1 = packets R at he
  dsimp only [batch,rate]
  simp only [he,Nat.mul_add]
  exact ⟨hx,(hw.widen le_rfl hc).trans (hy.widen le_rfl hp),
    Nat.add_le_add ht (hz.trans (Nat.mul_le_mul_right _ (StoredHead.slots_le q R)))⟩

def supply (H : ℕ) (d : Bank) (L : l → List (Fin n)) : Feed l n :=
  fun t =>
    let z := batch H d L t
    (z.1,z.2.2)

theorem supply_spec (q : ℕ) [Fact q.Prime] {N : Input n}
    (hd : capacity N ≤ d.size) (l u : Finset (Fin n)) :
    Supplies q (rate (bits (capacity N)) n) (support N l u)
      (supply (bits (capacity N)) d (sorted (support N l u))) := by
  intro t
  obtain ⟨he,_,ht⟩ := batch_spec q hd l u t
  exact ⟨he,ht⟩

end DyadicRank.StoredPackets
