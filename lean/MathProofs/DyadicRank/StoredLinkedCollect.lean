import MathProofs.DyadicRank.StoredLinkedPlace
import MathProofs.DyadicRank.StoredRootsVector

/-! First lay down the order, then the graph rows from last to
first. The vector of heads is in forward order for a single pass
over the reserved prefix. -/
noncomputable section
namespace DyadicRank.StoredLinked
open MomentStream (raw)
open Route (Input)
open StoredPath (Heap Chain Room Step)
open StoredTrie (buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
variable {A b c k n : ℕ} {s t : Heap} {m : Bank} {N : Input n}
  {xs vs : List (Fin n)} {rs : List ℕ}

inductive Bundle (A b : ℕ) (s : Heap) (N : Input n) (vs : List (Fin n)) :
    List (Fin n) → List ℕ → Prop
  | last {p : ℕ} (h : Above A b s vs p) : Bundle A b s N vs [] [p]
  | cons {p : ℕ} {x : Fin n} {xs : List (Fin n)} {rs : List ℕ}
      (h : Above A b s (N x) p) (tail : Bundle A b s N vs xs rs) :
      Bundle A b s N vs (x::xs) (p::rs)

theorem Bundle.keep (h : Bundle A b s N vs xs rs) (g : Step A s t k) :
    Bundle A b t N vs xs rs := by
  induction h with
  | last h => exact .last (h.keep g)
  | cons h _ ih => exact .cons (h.keep g) ih

theorem Bundle.length (h : Bundle A b s N vs xs rs) : rs.length = xs.length+1 := by
  induction h with
  | last _ => rfl
  | cons _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem Bundle.fits (h : Bundle A b s N vs xs rs) : ∀ p ∈ rs, p < 2^A := by
  induction h with
  | last h => simpa using h.fits
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h.fits
    · exact ih p hp

theorem Bundle.read (h : Bundle A b s N vs xs rs) (hw : Window 0 b s.mem m)
    (ha : c+(xs.length+1)*A < 2^A)
    (hr : (StoredRoots.scan A m (xs.length+1) c).1 = rs) :
    Heads A m N c xs ∧ Chain A (source m) vs (load A (c+xs.length*A) m).val := by
  induction h generalizing c with
  | @last p h =>
    rw [List.length_nil,StoredRoots.scan] at hr
    have he : (load A c m).val = p := (List.cons.inj hr).1
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero,he]
    exact ⟨trivial,h.chain hw⟩
  | @cons p x xs rs h _ ih =>
    rw [List.length_cons,Nat.succ_mul] at ha
    have hu := Bits.adc_spec A c A 0 (by omega) Nat.lt_two_pow_self (by decide)
    rw [List.length_cons,StoredRoots.scan] at hr
    simp only [hu,Nat.add_zero,List.cons.injEq] at hr
    have he : (load A c m).val = p := hr.1
    obtain ⟨ht,ho⟩ := ih (c := c+A) (by omega) hr.2
    have hc : c+(xs.length+1)*A = c+A+xs.length*A := by rw [Nat.succ_mul]; omega
    rw [Heads,he,List.length_cons,hc]
    exact ⟨⟨h.chain hw,ht⟩,ho⟩

def collect (A : ℕ) (N : Input n) (vs : List (Fin n)) (s : Heap) :
    List (Fin n) → List ℕ × Heap
  | [] =>
    let z := place A s vs
    ([z.1],z.2)
  | x::xs =>
    let t := collect A N vs s xs
    let z := place A t.2 (N x)
    (z.1::t.1,z.2)

theorem collect_spec (hn : n ≤ 2^A) (hb : b ≤ s.endPos) (N : Input n) (vs xs : List (Fin n))
    (hr : Room A s (raw N xs+vs.length)) :
    let z := collect A N vs s xs
    Step A s z.2 (raw N xs+vs.length) ∧ Bundle A b z.2 N vs xs z.1 ∧
      z.2.fee = s.fee+(raw N xs+vs.length)*buildRate A := by
  induction xs with
  | nil =>
    have he : raw N [] + vs.length = vs.length := Nat.zero_add _
    rw [he] at hr
    obtain ⟨hs,hi,hc⟩ := place_spec hn hb vs hr
    dsimp only
    rw [he]
    exact ⟨hs,.last hi,hc⟩
  | cons x xs ih =>
    have he : raw N (x::xs)+vs.length = raw N xs+vs.length+(N x).length := by
      simp only [raw,List.map_cons,List.sum_cons]
      omega
    rw [he] at hr
    obtain ⟨hs,hi,hc⟩ := ih (hr.less (Nat.le_add_right _ _))
    obtain ⟨ht,hu,hf⟩ := place_spec hn (hb.trans hs.up) (N x) (hs.next hr)
    dsimp only
    rw [he,collect]
    refine ⟨hs.thenDo ht,.cons hu (hi.keep ht),hf.trans ?_⟩
    rw [hc,Nat.add_mul (raw N xs+vs.length),Nat.add_assoc]

end DyadicRank.StoredLinked
