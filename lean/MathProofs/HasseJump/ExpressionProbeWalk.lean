import MathProofs.HasseJump.ExpressionProbeSplit
import MathProofs.HasseJump.ExpressionExteriorOrder

/-! # A leaf permutation and the number of terminal queries

The second projection counts every entry sent to the oracle, including
unbalanced trials. No size bound on a child other than strict decrease
is required. The empty region also has an interval in its output.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts Exterior
open Cuts.Numeric (code)

variable {n : ℕ}

def limit (k : ℕ) := 2 ^ (3*k+1)

def calls (T : Finset (Fin n)) :=
  if 2 ≤ T.card then (subsets (Frontier.Exact.row T).reverse).length else 0

abbrev Output (n : ℕ) := List (Fin n) × ℕ

def combine (T : Finset (Fin n)) (l r : Output n) : Output n :=
  (l.1 ++ r.1,l.2 + r.2 + calls T)

def walk (ask : Oracle (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n) → Output n
  | 0, S, _ => (Frontier.Exact.row S,0)
  | j+1, S, T =>
    if S.card ≤ 1 then (Frontier.Exact.row S,0) else
      let d := divide ask S T
      combine T (walk ask j d.left d.first) (walk ask j d.right d.second)

structure Record (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ)
    (S : Finset (Fin n)) (q : Output n) : Prop where
  clean : q.1.Nodup
  names : q.1.toFinset = S
  count : q.2 ≤ (S.card - 1) * limit k
  width : load G S ≤ limit k
  layout : ∀ l r : List ℕ,
    Layout G (Listed (intervals n (l ++ q.1.map Fin.val ++ r))) (limit k + limit k) S

private theorem root {xs : List (Fin n)} {S : Finset (Fin n)} (h : xs.toFinset = S)
    (l r : List ℕ) : Listed (intervals n (l ++ xs.map Fin.val ++ r)) S := by
  have e : Frontier.listing (List.range n) (xs.map Fin.val).toFinset = code S := by
    rw [← List.map_coe_finRange_eq_range,Frontier.listing,List.filter_map,code,
      Frontier.Exact.row,Frontier.listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,decide_eq_true_eq,← h,List.mem_toFinset,List.mem_map,
      Fin.val_inj,exists_eq_right]
  rw [Listed,← e]
  exact infix_mem _ _ _ _

variable {G : Fin n → Fin n → Prop} [DecidableRel G] {k b : ℕ}
  {S T : Finset (Fin n)} {q u : Output n} {d : Division (Fin n)}

theorem Record.join (cut : Split G k S d) (lim : T.card ≤ 3*k+1)
    (bound : load G S ≤ limit k) (a : Record G k d.left q) (c : Record G k d.right u) :
    Record G k S (combine T q u) := by
  have names : (q.1 ++ u.1).toFinset = S := by
    rw [List.toFinset_append,a.names,c.names,cut.cover]
  refine ⟨List.nodup_append.mpr ⟨a.clean,c.clean,?_⟩,names,?_,bound,?_⟩
  · intro x hx y hy e
    subst y
    refine disjoint_left.mp cut.sep (show x ∈ d.left from ?_) ?_
    · rw [← a.names]
      exact List.mem_toFinset.mpr hx
    · rw [← c.names]
      exact List.mem_toFinset.mpr hy
  · have size := card_union_of_disjoint cut.sep
    rw [cut.cover] at size
    have left := card_pos.mpr cut.left
    have right := card_pos.mpr cut.right
    have price : calls T ≤ limit k := by
      rw [calls,queries]
      split
      · exact Nat.pow_le_pow_right (by decide) lim
      · exact Nat.zero_le _
    refine (Nat.add_le_add (Nat.add_le_add a.count c.count) price).trans_eq ?_
    rw [← Nat.add_mul,← Nat.succ_mul]
    exact congrArg (fun j => j * limit k) (by omega)
  · intro l r
    change Layout G (Listed (intervals n (l ++ (q.1 ++ u.1).map Fin.val ++ r))) _ S
    have top := root names l r
    rw [← cut.cover] at top ⊢
    refine .split ?_ ?_ top cut.left cut.right cut.sep (Nat.add_le_add a.width c.width)
    · simpa only [List.map_append,List.append_assoc] using a.layout l (u.1.map Fin.val ++ r)
    · simpa only [List.map_append,List.append_assoc] using c.layout (l ++ q.1.map Fin.val) r

theorem walk_spec {ask : Oracle (Fin n)} (p : Plan G k b univ) (pos : 0 < k)
    (sym : ∀ x y, G x y → G y x) (ok : Separates G ask)
    (h : Tests G S T) (lim : T.card ≤ 3*k+1) {j : ℕ} (fuel : S.card < j) :
    Record G k S (walk ask j S T) := by
  induction j generalizing S T with
  | zero => omega
  | succ j ih =>
    have bound : load G S ≤ limit k := (h.binary sym).trans (Nat.pow_le_pow_right (by decide) lim)
    rw [walk]
    split
    · rename_i small
      exact ⟨Frontier.Exact.row_nd S,Frontier.Exact.row_set S,Nat.zero_le _,bound,
        fun l r => .base (root (Frontier.Exact.row_set S) l r) small⟩
    · rename_i large
      have cut := divide_spec p pos ok (by omega : 2 ≤ S.card) h lim
      have size := card_union_of_disjoint cut.sep
      rw [cut.cover] at size
      have l := card_pos.mpr cut.left
      have r := card_pos.mpr cut.right
      exact Record.join cut lim bound (ih cut.first cut.small (by omega))
        (ih cut.second cut.short (by omega))

end HasseJump.Clique.Search.Probe
