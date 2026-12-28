import MathProofs.DyadicRank.MomentStreamInput

/-! The guard on the number of reads is uniform across rows. No
list of targets, row lengths or inverse permutation is computed. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentSep.Marks (same same_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k fuel : ℕ} {a b : Bank} {x : Fin n} {xs : List (Fin n)} {s : Finset (Fin n)}

structure Reply (A : ℕ) where
  pos : Option (Word A)
  stamps : Bank
  hit : Bool
  cost : ℕ

def row (x : Fin n) (b : Bank) : ℕ → Option (Word A) → Bank → ℕ → Reply A
  | 0, c, a, _ => ⟨c,a,false,0⟩
  | f+1, c, a, d =>
    let u := readWord n b c
    match u.1 with
    | none =>
      let q := same (bits n) d (n-1)
      ⟨u.2.1,a,q.1,u.2.2+q.2⟩
    | some y =>
      let t := touch A x y a d
      let v := row x b f u.2.1 t.1 t.2.1
      {v with cost := u.2.2+t.2.2+v.cost}

def line (ys : List (Fin n)) (us : List (Option (Fin n))) := ys.map some ++ none :: us

def rowCost (A h l : ℕ) := l*(inputCost A h+touchCost A h)+(inputCost A h+2*h)

theorem row_spec (ha : n*bits n < 2^A) (hf : Fresh a xs) (hx : x ∉ xs) (hs : Seen a x s)
    (ys : List (Fin n)) (us : List (Option (Fin n)))
    (hr : Reads A b k (line ys us)) (hl : ys.length < fuel) :
    ∃ a' : Bank, Fresh a' xs ∧ Reads A b (k+(ys.length+1)*bits n) us ∧
      row x b fuel (addr A k) a s.card =
        ⟨addr A (k+(ys.length+1)*bits n),a',
          decide ((s ∪ ys.toFinset).card = n-1),rowCost A (bits n) ys.length⟩ := by
  induction ys generalizing a k fuel s with
  | nil =>
    cases fuel with
    | zero => simp at hl
    | succ f =>
      rw [line,List.map_nil,List.nil_append] at hr
      obtain ⟨hu,ht⟩ := readWord_eq hr
      have hq := same_eq (count_lt s) ((Nat.sub_le n 1).trans_lt (lt_two_pow n))
      refine ⟨a,hf,by simpa using ht,?_⟩
      simp [row,hu,hq,rowCost]
  | cons y ys ih =>
    cases fuel with
    | zero => simp at hl
    | succ f =>
      rw [line,List.map_cons,List.cons_append] at hr
      obtain ⟨hu,ht⟩ := readWord_eq hr
      obtain ⟨he,hv⟩ := stamp hf hx hs y
      obtain ⟨a',hf',hr',hw⟩ := ih he hv ht (Nat.lt_of_succ_lt_succ hl)
      have hk : k+bits n+(ys.length+1)*bits n = k+((y::ys).length+1)*bits n := by
        rw [List.length_cons]; ring
      have hi : insert y s ∪ ys.toFinset = s ∪ (y::ys).toFinset := by
        ext z
        simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
        tauto
      rw [hk] at hr'
      rw [hk,hi] at hw
      refine ⟨a',hf',hr',?_⟩
      have hc : inputCost A (bits n)+touchCost A (bits n)+rowCost A (bits n) ys.length =
          rowCost A (bits n) (y::ys).length := by rw [List.length_cons]; unfold rowCost; ring
      simp only [row,hu,touch_eq ha hs y,hw,hc]

end DyadicRank.MomentStream
