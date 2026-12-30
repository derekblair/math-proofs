import MathProofs.DyadicRank.StoredFlatPanel
import MathProofs.DyadicRank.StoredWordPanelSupply
import MathProofs.DyadicRank.FermatRec

/-! Keep two root slots for every directed cut, including cuts
with an empty shore. The occupied nodes share one host bound. -/
namespace DyadicRank.StoredFlat
open Route (Trie Panel Input Tables route)
open StoredStream (clean routing routing_le)
variable {n : ℕ}

def panels (n : ℕ) : (h : ℕ) → Tables n h → List (Panel n)
  | 0, _ => []
  | h+1, t => t.lr :: t.rl :: (panels n h t.ll ++ panels n h t.rr)

def trees (P : Panel n) := [mask P,pairs P]

def nodes (ts : List (Trie Unit)) := (ts.map Trie.size).sum

theorem route_nodes (N : Input n) (d : ℕ) (vs : List (Fin n)) :
    nodes ((panels n d (route N d vs).1).flatMap trees) ≤ 2*(route N d vs).2 := by
  induction d generalizing vs with
  | zero => simp [panels,nodes,route]
  | succ d ih =>
    have hx := panel_size N (left vs) (right vs)
    have hy := panel_size N (right vs) (left vs)
    have hl := ih (left vs)
    have hr := ih (right vs)
    simp only [nodes] at hl hr
    simp only [nodes,route,panels,List.flatMap_cons,List.flatMap_append,trees,List.cons_append,
      List.nil_append,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    omega

theorem nodes_le (o : Order (Fin n)) (N : Input n) :
    nodes ((panels n (depth o) (route (clean N) (depth o) o.vertices).1).flatMap trees) ≤
      2*routing n (Arena.entries N) :=
  (route_nodes _ _ _).trans (Nat.mul_le_mul_left 2 (routing_le o N))

theorem panels_count (h : ℕ) (T : Tables n h) :
    (panels n h T).length + 2 = 2^h*2 := by
  induction h with
  | zero => simp [panels]
  | succ h ih =>
    have hl := ih T.ll
    have hr := ih T.rr
    rw [panels,List.length_cons,List.length_cons,List.length_append,pow_succ]
    omega

theorem panels_le (o : Order (Fin n)) (T : Tables n (depth o)) :
    (panels n (depth o) T).length ≤ 4*n := by
  have hb : 2^depth o ≤ 2*n+1 := by
    rw [depth,Arena.length_eq]
    cases n with
    | zero => simp
    | succ n => exact (Fermat.two_pow_clog_lt (Nat.succ_pos n)).le.trans (Nat.le_succ _)
  have h := panels_count _ T
  omega

theorem trees_le (o : Order (Fin n)) (T : Tables n (depth o)) :
    ((panels n (depth o) T).flatMap trees).length ≤ 8*n := by
  have h (ps : List (Panel n)) : (ps.flatMap trees).length = ps.length*2 := by
    induction ps with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rfl
  rw [h]
  have ht := panels_le o T
  omega

end DyadicRank.StoredFlat
