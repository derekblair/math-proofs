import MathProofs.DyadicRank.MomentStreamInput

/-! Serialize one sorted support in a dirty bit interval. The null
code makes exhaustion observable without a length lookup. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentPacked.Cursor (push push_eq)
open MomentStream (Reads price)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window store_spec)
variable {n A k : ℕ} {d : Bank}

def line (xs : List (Fin n)) : List (Option (Fin n)) := xs.map some ++ [none]

def write : List (Option (Fin n)) → Option (Word A) → Bank → Bank × Option (Word A) × ℕ
  | [], c, d => (d,c,0)
  | u::us, c, d =>
    let t := push (bits n) c (MomentLink.address u) d
    let v := addAddr c (addr A (bits n))
    let r := write us v.1 t.1
    (r.1,r.2.1,price A t+v.2+r.2.2)

def stamp (A n : ℕ) := bits n*(A+2)+bits n*A+A

theorem write_spec (us : List (Option (Fin n))) (hd : k+us.length*bits n ≤ d.size)
    (ha : k+us.length*bits n < 2^A) :
    let z := write us (addr A k) d
    Window k (k+us.length*bits n) d z.1 ∧ Reads A z.1 k us ∧
      z.2.1 = addr A (k+us.length*bits n) ∧ z.2.2 = us.length * stamp A n := by
  induction us generalizing d k with
  | nil =>
    simp only [write,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,trivial,by trivial,by trivial⟩
  | cons u us ih =>
    have he : k+(u::us).length*bits n = k+bits n+us.length*bits n := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    rw [he] at hd ha
    have hk : k+bits n < 2^A := by omega
    obtain ⟨hw,hv⟩ := store_spec (k := k) (a := d) (MomentLink.address u) (by omega)
    obtain ⟨ht,hr,ha',hc⟩ := ih (hd.trans_eq hw.size.symm) ha
    simp only [write,push_eq _ d hk,addAddr_eq,he,Reads]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (ht.widen (Nat.le_add_right _ _) le_rfl),⟨?_,hk,?_,hr⟩,ha',?_⟩
    · rw [ht.size,hw.size]
      omega
    · exact (ht.read (Or.inl le_rfl)).trans hv
    · rw [hc,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm (stamp A n) _

end DyadicRank.StoredHead
