import MathProofs.DyadicRank.StoredBankHost
import MathProofs.DyadicRank.StoredWordNodes
import MathProofs.DyadicRank.StoredHitPrimes

/-! The row openings and interpolation probes are a separate schedule
on the same field plans. Sum over actual moduli before bounding them. -/
noncomputable section
namespace DyadicRank.StoredBank
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open MomentLocal (quota)
open Batch (bits)
open Route (Input Tables route)
open StoredHead (capacity)
open StoredHit (width Frame Prime expected)
open StoredStream (clean visits readRate)
variable {n b c k r p q : ℕ} [Fact q.Prime] {a m s : Bank} {N : Input n}

def paths (q : ℕ) [Fact q.Prime] (N : Input n) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | h+1, vs =>
    let l := left vs
    let u := right vs
    paths q N h l + paths q N h u +
      visits q N l.toFinset u.toFinset + visits q N u.toFinset l.toFinset

theorem paths_le (N : Input n) (h : ℕ) (vs : List (Fin n)) :
    paths q N h vs ≤ StoredPivot.fees q N h vs * readRate n := by
  induction h generalizing vs with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    simp only [paths,StoredPivot.fees,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _))
      (StoredStream.visits_le N _ _)) (StoredStream.visits_le N _ _)

def reads (o : Order (Fin n)) (N : Input n) (qs : List (Prime b)) :=
  (qs.map fun q : StoredHit.Prime b =>
    letI : Fact q.val.Prime := ⟨q.property.1⟩
    paths q.val N (depth o) o.vertices).sum

def many (H c k r : ℕ) (o : Order (Fin n)) (T : Tables n (depth o)) (a : Bank) :
    List (Prime b) → Bank → Bank → List (Frame n) × Bank × Bank × ℕ
  | [], m, s => ([],m,s,0)
  | q::qs, m, s =>
    let z := visit H b q.val c k r a (depth o) o.vertices T m s
    let t := many H c k r o T a qs z.2.1 z.2.2.1
    (⟨q.val,z.1⟩::t.1,t.2.1,t.2.2.1,z.2.2.2+t.2.2.2)

set_option maxHeartbeats 1600000 in
theorem many_spec (o : Order (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hk : bounded (Sparse.host N) r (depth o) o.vertices)
    (qs : List (Prime b)) (hd : capacity N ≤ a.size) (hm : c+2*r*(2*r*b) ≤ m.size)
    (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let H := bits (capacity N)
    let z := many H c k r o (route (clean N) (depth o) o.vertices).1 a qs m s
    z.1 = qs.map (expected o N) ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 + reads o N qs ≤ qs.length * (quota n (Arena.entries N) r p *
        StoredPivot.rate (depth o) * (StoredHead.rate H n+rate A b+readRate n)) := by
  induction qs generalizing m s with
  | nil => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,Nat.zero_le _⟩
  | cons q qs ih =>
    let : Fact q.val.Prime := ⟨q.property.1⟩
    obtain ⟨he,hu,hv,hf⟩ := visit_spec q.property.2 _ _ hr hk hd hm hs
    obtain ⟨ht,hx,hy,hg⟩ := ih (hm.trans_eq hu.size.symm) (hs.trans_eq hv.size.symm)
    have h := Nat.add_le_add hf (paths_le (q := q.val) N (depth o) o.vertices)
    rw [← Nat.mul_add] at h
    have hc := h.trans (Nat.mul_le_mul_right _
      (StoredPivot.quota_bound (q := q.val) o N hr hp hk))
    refine ⟨?_,hu.trans hx,hv.trans hy,?_⟩
    · simp only [many,List.map_cons,expected,ht,he]
    · simp only [many,reads,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul qs.length]
      rw [add_add_add_comm,Nat.add_comm (_ * _) (_ * _)]
      exact Nat.add_le_add hc hg

end DyadicRank.StoredBank
