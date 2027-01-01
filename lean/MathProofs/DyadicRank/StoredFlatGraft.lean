import MathProofs.DyadicRank.RouteBlock

/-! Replace each row at depth d by a trie. Reading the low d
bits chooses that row. The remaining bits select an entry of its
replacement. An absent row has an empty replacement. -/
namespace DyadicRank.StoredFlat
open Route (Trie Panel Row)
open Route.Trie (put)
variable {n d : ℕ}

def graft (f : Row n → Trie Unit) : ℕ → Panel n → Trie Unit
  | 0, .leaf r => f r
  | h+1, .fork l r => .fork (graft f h l) (graft f h r)
  | _, _ => .nil

theorem read_graft (f : Row n → Trie Unit) (P : Panel n) (x y e : ℕ) (hx : x < 2^d) :
    (Trie.read (d+e) (x+2^d*y) (graft f d P)).1 =
      (Trie.read e y (((Trie.read d x P).1.map f).getD .nil)).1 := by
  induction d generalizing P x with
  | zero =>
    have h : x = 0 := by rw [pow_zero] at hx; omega
    cases P <;> simp [graft,h,Trie.read,Trie.value]
  | succ d ih =>
    have he : 2^(d+1)*y = 2^d*y*2 := by rw [pow_succ,Nat.mul_right_comm]
    rw [pow_succ] at hx
    have hb : (x+2^(d+1)*y)%2 = x%2 := by rw [he]; omega
    have ha : (x+2^(d+1)*y)/2 = x/2+2^d*y := by rw [he]; omega
    have h (T : Panel n) := ih T (x/2) (by omega)
    cases P with
    | nil => simp [graft]
    | leaf v => simp [graft,Trie.read,Trie.lo,Trie.hi]
    | fork l r =>
      rw [Nat.succ_add]
      by_cases ht : x%2 = 0 <;> simp [graft,Trie.read,Trie.lo,Trie.hi,hb,ha,ht,h]

theorem put_graft (f : Row n → Trie Unit) (P : Panel n) (d k : ℕ) (v : Row n) :
    (graft f d (put d k v P).1).size ≤ (graft f d P).size+d+(f v).size := by
  induction d generalizing P k with
  | zero => simp [put,graft]
  | succ d ih =>
    have h : (graft f d P.lo).size + (graft f d P.hi).size ≤ (graft f (d+1) P).size := by
      cases P <;> simp [Trie.lo,Trie.hi,graft,Trie.size]
    have hl := ih P.lo (k/2)
    have hr := ih P.hi (k/2)
    by_cases hk : k%2 = 0 <;> simp only [put,hk,ite_true,ite_false,graft,Trie.size] <;> omega

end DyadicRank.StoredFlat
