import MathProofs.DyadicRank.StoredFlatGraft

/-! The source mask retains even a present row with no neighbors.
In the pair trie the low bits identify a row and the high bits
identify a target. Both trees have only unit payloads. -/
namespace DyadicRank.StoredFlat
open Route (Trie Panel Row Input height fetch write row member empty pack fill panel)
variable {n : ℕ}

def mask (P : Panel n) := graft (fun _ => .leaf ()) (height n) P

def pairs (P : Panel n) := graft Row.seen (height n) P

theorem mask_eq (P : Panel n) (x : Fin n) :
    (fetch (mask P) x).1.isSome = (fetch P x).1.isSome := by
  have hx : x.val < 2^height n := x.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have h := read_graft (fun _ => .leaf ()) P x.val 0 0 hx
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at h
  unfold fetch mask
  rw [h]
  cases (Trie.read (height n) x.val P).1 <;> rfl

theorem pairs_eq (P : Panel n) (x y : Fin n) :
    (Trie.read (height n+height n) (x.val+2^height n*y.val) (pairs P)).1.isSome =
      member (row P x) y := by
  have hx : x.val < 2^height n := x.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  rw [pairs,read_graft Row.seen P x.val y.val (height n) hx,member,row,fetch,fetch]
  cases (Trie.read (height n) x.val P).1 <;> rfl

theorem fill_size (N : Input n) (t : Row n) (xs : List (Fin n)) :
    let z := fill N t xs
    (mask z.1).size + (pairs z.1).size ≤ 2*z.2 := by
  induction xs with
  | nil => cases h : height n <;> simp [fill,mask,pairs,h,graft,Trie.size]
  | cons x xs ih =>
    let a := fill N t xs
    let p := pack (member t) (N x)
    have hm : (mask (write a.1 x p).1).size ≤ (mask a.1).size+height n+1 :=
      put_graft (fun _ => .leaf ()) a.1 (height n) x.val p
    have hp : (pairs (write a.1 x p).1).size ≤ (pairs a.1).size+height n+p.seen.size :=
      put_graft Row.seen a.1 (height n) x.val p
    have hs : p.seen.size+p.keys.length ≤ p.cost := Route.pack_space _ _
    change (mask a.1).size+(pairs a.1).size ≤ 2*a.2 at ih
    change (mask (write a.1 x p).1).size+(pairs (write a.1 x p).1).size ≤
      2*(a.2+p.cost+(write a.1 x p).2+1)
    rw [Route.write_cost]
    omega

theorem panel_size (N : Input n) (xs ys : List (Fin n)) :
    let P := (panel N xs ys).1
    (mask P).size + (pairs P).size ≤ 2*(panel N xs ys).2 :=
  (fill_size N (Route.mask ys) xs).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end DyadicRank.StoredFlat
