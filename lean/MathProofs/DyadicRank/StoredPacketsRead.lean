import MathProofs.DyadicRank.StoredPacketsPoll

/-! Read each key and sweep the candidate order against the next
hit name. One final read consumes the hit terminator. The next key
comes from this cursor, with no supplied packet sizes or addresses. -/
noncomputable section
namespace DyadicRank.StoredPackets
open Arena (Word)
open Batch (bits)
open StoredPivot (order order_length)
open MomentStream (Reads readWord readWord_eq inputCost)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} {n H k : ℕ} {d : Bank} {f : I → Fin n}

def consume (f : I → Fin n) (d : Bank) :
    List I → Option (Word H) → List I × Option (Word H) × ℕ
  | [], c =>
    let a := readWord n d c
    ([],a.2)
  | i::is, c =>
    let z := poll (f i) d c
    let a := consume f d is z.2.1
    (if z.1 then i::a.1 else a.1,a.2.1,z.2.2+a.2.2)

theorem consume_spec [DecidableEq I] (hf : Function.Injective f) (t : Finset I)
    (is : List I) (hn : is.Nodup) (tail : List (Option (Fin n)))
    (h : Reads H d k (flags f t is ++ tail)) :
    let z := consume f d is (addr H k)
    z.1 = is.filter (fun i => decide (i ∈ t)) ∧
      z.2.2 ≤ is.length*probe H n + inputCost H (bits n) ∧
      ∃ j, z.2.1 = addr H j ∧ Reads H d j tail := by
  induction is generalizing k with
  | nil =>
    change Reads H d k (none::tail) at h
    obtain ⟨he,ht⟩ := readWord_eq h
    simp only [consume,he,List.filter_nil,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨trivial,le_rfl,_,rfl,ht⟩
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    obtain ⟨he,hp,j,hc,ht⟩ := poll_spec hf t i is hi tail h
    obtain ⟨hv,ha,hb⟩ := ih hs ht
    simp only [consume,hc,he,hv,List.filter_cons,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,(Nat.add_le_add hp ha).trans_eq (by omega),hb⟩

variable [LinearOrder I] [Fintype I]

def packed (f : I → Fin n) : List (Fin n × Finset I) → List (Option (Fin n))
  | [] => [none]
  | a::as => some a.1 :: (flags f a.2 (order I) ++ packed f as)

def read (f : I → Fin n) (d : Bank) :
    ℕ → Option (Word H) → List (Fin n × Finset I) × ℕ
  | 0, _ => ([],0)
  | r+1, c =>
    let a := readWord n d c
    match a.1 with
    | none => ([],a.2.2)
    | some x =>
      let z := consume f d (order I) a.2.1
      let u := read f d r z.2.1
      ((x,z.1.toFinset)::u.1,a.2.2+z.2.2+u.2)

theorem mask_eq (t : Finset I) :
    ((order I).filter (fun i => decide (i ∈ t))).toFinset = t := by
  ext i
  simp [order]

def allowance (H n d : ℕ) := inputCost H (bits n) + (d*probe H n + inputCost H (bits n))

theorem read_spec (hf : Function.Injective f) (as : List (Fin n × Finset I))
    (r : ℕ) (hr : as.length ≤ r) (h : Reads H d k (packed f as)) :
    let z := read f d (r+1) (addr H k)
    z.1 = as ∧ z.2 ≤ as.length*allowance H n (Fintype.card I) + inputCost H (bits n) := by
  induction as generalizing k r with
  | nil =>
    rw [packed] at h
    simp [read,(readWord_eq h).1]
  | cons a as ih =>
    rw [packed] at h
    obtain ⟨he,ht⟩ := readWord_eq h
    obtain ⟨hv,hp,j,hc,hu⟩ :=
      consume_spec hf a.2 (order I) (Finset.sort_nodup _ _) (packed f as) ht
    rw [List.length_cons] at hr
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨hx,hy⟩ := ih r (by omega) hu
      rw [order_length] at hp
      dsimp only
      rw [read]
      simp only [he,hc,hv,hx,mask_eq,List.length_cons,Nat.succ_mul]
      refine ⟨trivial,(Nat.add_le_add (Nat.add_le_add_left hp _) hy).trans_eq ?_⟩
      unfold allowance
      omega

end DyadicRank.StoredPackets
