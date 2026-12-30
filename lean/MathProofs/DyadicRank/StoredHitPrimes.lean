import MathProofs.DyadicRank.StoredHitHost
import MathProofs.DyadicRank.StoredPivotQuota

/-! Reuse the same regions across fields. Each list of strips carries
its own modulus. The quota is common, even when ranks change. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open MomentLocal (quota)
variable {n b c k r p : ℕ} {m s : Bank}

abbrev Prime (b : ℕ) := {q : ℕ // q.Prime ∧ q ≤ 2^b}

structure Frame (n : ℕ) where
  modulus : ℕ
  terms : List (Hier.Strip (Fin n) (ZMod modulus))

def expected (o : Order (Fin n)) (N : Fin n → List (Fin n)) (q : Prime b) : Frame n :=
  letI : Fact q.val.Prime := ⟨q.property.1⟩
  ⟨q.val,strips q.val N (depth o) o.vertices⟩

def many (c k r : ℕ) (o : Order (Fin n)) (N : Fin n → List (Fin n)) :
    List (Prime b) → Bank → Bank → List (Frame n) × Bank × Bank × ℕ
  | [], m, s => ([],m,s,0)
  | q::qs, m, s =>
    letI : Fact q.val.Prime := ⟨q.property.1⟩
    let z := visit b q.val c k r N (depth o) o.vertices m s
    let t := many c k r o N qs z.2.1 z.2.2.1
    (⟨q.val,z.1⟩::t.1,t.2.1,t.2.2.1,z.2.2.2+t.2.2.2)

set_option maxHeartbeats 1400000 in
theorem many_spec (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hk : bounded (Sparse.host N) r (depth o) o.vertices)
    (qs : List (Prime b)) (hm : c+2*r*(2*r*b) ≤ m.size)
    (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let z := many c k r o N qs m s
    z.1 = qs.map (expected o N) ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ qs.length * (quota n (Arena.entries N) r p *
        StoredPivot.rate (depth o) * rate A b) := by
  induction qs generalizing m s with
  | nil => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,Nat.zero_le _⟩
  | cons q qs ih =>
    let : Fact q.val.Prime := ⟨q.property.1⟩
    obtain ⟨he,hu,hv,hf⟩ := visit_spec q.property.2 N _ _ hr hk hm hs
    obtain ⟨ht,hx,hy,hg⟩ := ih (hm.trans_eq hu.size.symm) (hs.trans_eq hv.size.symm)
    have h := hf.trans (Nat.mul_le_mul_right _
      (StoredPivot.quota_bound (q := q.val) o N hr hp hk))
    refine ⟨?_,hu.trans hx,hv.trans hy,(Nat.add_le_add h hg).trans_eq ?_⟩
    · simp only [many,List.map_cons,expected,ht,he]
    · rw [List.length_cons,Nat.succ_mul qs.length,Nat.add_comm]

end DyadicRank.StoredHit
