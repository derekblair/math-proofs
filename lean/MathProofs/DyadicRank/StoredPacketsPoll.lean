import MathProofs.DyadicRank.StoredHeadRead

/-! Encode a membership vector by listing just the names with a
positive flag. On a miss the next candidate rereads the same word.
The last hit can be followed by any number of negative flags. -/
noncomputable section
namespace DyadicRank.StoredPackets
open Arena (Word)
open Batch (bits)
open StoredHead (line)
open StoredStream (width atMost atMost_spec)
open MomentStream (Reads readWord readWord_eq inputCost)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [DecidableEq I] {n H k : ℕ} {d : Bank}

def same (i : Fin n) : Option (Fin n) → Bool × ℕ
  | none => (false,0)
  | some j =>
    let a := atMost i j
    let b := atMost j i
    (a.1 && b.1,a.2+b.2)

theorem same_spec (i : Fin n) (v : Option (Fin n)) :
    (same i v).1 = decide (some i = v) ∧ (same i v).2 ≤ 2*width n := by
  cases v with
  | none => simp [same]
  | some j => simp [same,atMost_spec,two_mul,le_antisymm_iff]

def flags (f : I → Fin n) (t : Finset I) (is : List I) :=
  line ((is.filter fun i => decide (i ∈ t)).map f)

def probe (H n : ℕ) := inputCost H (bits n) + 2*width n + 1

def poll (x : Fin n) (d : Bank) (c : Option (Word H)) :=
  let z := readWord n d c
  let a := same x z.1
  (a.1,if a.1 then z.2.1 else c,z.2.2+a.2+1)

theorem miss {x : Fin n} (xs : List (Fin n)) (hx : x ∉ xs)
    (tail : List (Option (Fin n))) (h : Reads H d k (line xs ++ tail)) :
    let z := poll x d (addr H k)
    z.1 = false ∧ z.2.1 = addr H k ∧ z.2.2 ≤ probe H n := by
  have he : ∃ v vs, line xs ++ tail = v :: vs ∧ some x ≠ v := by
    cases xs with
    | nil => exact ⟨none,tail,rfl,by simp⟩
    | cons i is => exact ⟨some i,line is ++ tail,rfl,by simp at hx; simp [hx.1]⟩
  obtain ⟨v,vs,hv,hn⟩ := he
  rw [hv] at h
  obtain ⟨hr,_⟩ := readWord_eq h
  obtain ⟨ht,hb⟩ := same_spec x v
  simp only [poll,hr,ht,hn,decide_false,Bool.false_eq_true,ite_false]
  exact ⟨trivial,trivial,Nat.add_le_add_right (Nat.add_le_add_left hb _) _⟩

theorem poll_spec {f : I → Fin n} (hf : Function.Injective f) (t : Finset I)
    (i : I) (is : List I) (hi : i ∉ is) (tail : List (Option (Fin n)))
    (h : Reads H d k (flags f t (i::is) ++ tail)) :
    let z := poll (f i) d (addr H k)
    z.1 = decide (i ∈ t) ∧ z.2.2 ≤ probe H n ∧
      ∃ j, z.2.1 = addr H j ∧ Reads H d j (flags f t is ++ tail) := by
  by_cases e : i ∈ t
  · have he : flags f t (i::is) = some (f i) :: flags f t is := by
      simp [flags,line,e]
    rw [he,List.cons_append] at h
    obtain ⟨hr,ht⟩ := readWord_eq h
    have hp := same_spec (f i) (some (f i))
    simp only [poll,hr,hp.1,decide_true,e,ite_true]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add_left hp.2 _) _,_,rfl,ht⟩
  · have he : flags f t (i::is) = flags f t is := by simp [flags,e]
    rw [he] at h
    have hn : f i ∉ (is.filter fun x => decide (x ∈ t)).map f := by
      intro hm
      obtain ⟨j,hj,hf'⟩ := List.mem_map.mp hm
      exact hi (hf hf' ▸ (List.mem_filter.mp hj).1)
    obtain ⟨hv,ha,hb⟩ := miss _ hn tail h
    exact ⟨hv.trans (by simp [e]),hb,k,ha,h⟩

end DyadicRank.StoredPackets
