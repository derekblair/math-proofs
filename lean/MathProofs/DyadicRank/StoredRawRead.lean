import MathProofs.DyadicRank.MomentStreamImage

/-! Read the original directed lists before cleaning. The cursor crosses
row boundaries at the null words. The fuel uses the total raw length
and is independent of the unknown row lengths. -/
noncomputable section
namespace DyadicRank.StoredRaw
open Arena (Word)
open Batch (bits)
open Route (Input)
open MomentStream (Reads readWord readWord_eq inputCost width line stream raw raw_eq Encoded)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e k A : ℕ} {a : Bank} {N : Input n}

def row (n : ℕ) (a : Bank) : ℕ → Option (Word A) → List (Fin n) × Option (Word A) × ℕ
  | 0, c => ([],c,0)
  | f+1, c =>
    let u := readWord n a c
    match u.1 with
    | none => ([],u.2.1,u.2.2+1)
    | some y =>
      let z := row n a f u.2.1
      (y::z.1,z.2.1,u.2.2+1+z.2.2)

theorem row_spec (ys : List (Fin n)) (tail : List (Option (Fin n)))
    (h : Reads A a k (line ys tail)) (he : ys.length ≤ e) :
    row n a (e+1) (addr A k) =
      (ys,addr A (k+(ys.length+1)*bits n),(ys.length+1)*(inputCost A (bits n)+1)) ∧
      Reads A a (k+(ys.length+1)*bits n) tail := by
  induction ys generalizing k e with
  | nil =>
    change Reads A a k (none::tail) at h
    obtain ⟨hu,ht⟩ := readWord_eq h
    simp [row,hu,ht]
  | cons y ys ih =>
    change Reads A a k (some y :: line ys tail) at h
    obtain ⟨hu,ht⟩ := readWord_eq h
    rw [List.length_cons] at he
    cases e with
    | zero => omega
    | succ e =>
      obtain ⟨hz,hr⟩ := ih ht (Nat.le_of_succ_le_succ he)
      have hk : k+bits n+(ys.length+1)*bits n = k+(ys.length+1+1)*bits n := by ring
      rw [hk] at hz hr
      rw [List.length_cons,row]
      simp only [hu,hz]
      exact ⟨by rw [Nat.succ_mul (ys.length+1) (inputCost A (bits n)+1),Nat.add_comm (inputCost _ _ + 1)],hr⟩

def rows (e : ℕ) (a : Bank) : List (Fin n) → Option (Word A) → Input n × ℕ
  | [], _ => (fun _ => [],0)
  | x::xs, c =>
    let z := row n a (e+1) c
    let t := rows e a xs z.2.1
    (Function.update t.1 x z.1,z.2.2+1+t.2)

theorem rows_spec (N : Input n) (xs : List (Fin n))
    (h : Reads A a k (stream N xs)) (he : raw N xs ≤ e) :
    let z := rows e a xs (addr A k)
    (∀ x ∈ xs, z.1 x = N x) ∧
      z.2 = (xs.length+raw N xs)*(inputCost A (bits n)+1)+xs.length := by
  induction xs generalizing k with
  | nil => simp [rows,raw]
  | cons x xs ih =>
    have hr : raw N (x::xs) = (N x).length+raw N xs := by
      simp only [raw,List.map_cons,List.sum_cons]
    rw [hr] at he
    rw [stream] at h
    obtain ⟨hz,ht⟩ := row_spec _ _ h (show (N x).length ≤ e by omega)
    obtain ⟨hv,hp⟩ := ih ht (by omega)
    simp only [rows,hz,hp,hr,List.length_cons]
    refine ⟨?_,by ring⟩
    intro y hy
    by_cases hyx : y = x
    · subst y
      rw [Function.update_self]
    · rw [Function.update_of_ne hyx]
      exact hv y ((List.mem_cons.mp hy).resolve_left hyx)

def read (n e : ℕ) (a : Bank) : Input n × ℕ :=
  rows e a (List.finRange n) (addr (width n e) 0)

def price (n e : ℕ) := (n+e)*(inputCost (width n e) (bits n)+1)+n

theorem read_spec (h : Encoded N a) :
    read n (Arena.entries N) a = (N,price n (Arena.entries N)) := by
  obtain ⟨hv,hp⟩ := rows_spec N (List.finRange n) h (raw_eq N).le
  rw [List.length_finRange,raw_eq] at hp
  exact Prod.ext (funext fun x => hv x (List.mem_finRange x)) hp

end DyadicRank.StoredRaw
