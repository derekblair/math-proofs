import MathProofs.HasseJump.ExtremaAssembly
import MathProofs.HasseJump.CountLimits

/-! # Structural bounds for the signed program of a supplied expression

Each key costs two instructions, including the ones with empty sums.
At a union one pair of child keys can supply a product for each joint
order. The address bound is inherited from the paired writes.
-/
namespace HasseJump.Extrema.Program
open Clique CountProgram URMTreewidth
open CountProgram.Builder (Names)
open scoped Classical

def fanIn (n k : ℕ) :=
  let a := Extrema.capacity n k
  a * (a * (4*k+1)^(4*k)) + a + 2

variable {α V K : Type}

private theorem flat_bound {m : ℕ} (xs : List α) (f : α → Line)
    (h : ∀ u, (f u).length ≤ m) : (xs.flatMap f).length ≤ xs.length * m := by
  rw [List.length_flatMap]
  exact HasseTreedepth.Param.sum_map_le_of_mem fun u _ => h u

theorem single_bound (xs : List α) (f : α → Line) (h : ∀ u, (f u).length ≤ 1) :
    (xs.flatMap f).length ≤ xs.length :=
  (flat_bound xs f h).trans (Nat.mul_one _).le

theorem pair_bound (i j : Names) (d : ℤ) : (signedPair i j d).length ≤ 1 := by
  unfold signedPair
  split <;> simp [Builder.term]

private theorem orderLine_bound [DecidableEq V] (A : Finset V) (a b : Names)
    (f : (V → ℕ) → ℤ) : (orderLine A a b f).length ≤ Fintype.card (WeakOrder A) := by
  unfold orderLine
  calc
    _ ≤ (Finset.univ : Finset (WeakOrder A)).toList.length := by
      apply single_bound
      intro w
      exact pair_bound _ _ _
    _ = _ := by rw [Finset.length_toList,Finset.card_univ]

theorem jointLine_bound [DecidableEq K] (X Y : Finset (Pin K))
    (xs ys : List (Key K)) (i j : Key K → Names) (k : Test K) :
    (jointLine X Y xs ys i j k).length ≤
      xs.length * (ys.length * Fintype.card (WeakOrder ↥(X ∪ Y))) := by
  unfold jointLine
  apply flat_bound
  intro u
  apply flat_bound
  intro v
  exact orderLine_bound _ _ _ _

private theorem append_node [DecidableEq α] {p : Plan} {m a d : ℕ}
    (f : α → Line) (xs : List α) (before : p.length ≤ m + 2*d*a)
    (rows : xs.length ≤ a) :
    (Builder.batch p f xs).1.length ≤ m + 2*(d+1)*a := by
  rw [Builder.batch_length,Nat.mul_add 2 d 1,Nat.mul_one,Nat.add_mul,← Nat.add_assoc]
  exact Nat.add_le_add before (Nat.mul_le_mul_left 2 rows)

private theorem siblings {m n s a i j : ℕ} (l : n ≤ m + 2*i*a) (r : s ≤ n + 2*j*a) :
    s ≤ m + 2*(i+j)*a := by
  rw [Nat.mul_add,Nat.add_mul,← Nat.add_assoc]
  exact r.trans (Nat.add_le_add_right l _)

variable [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K] [Nonempty V]

private theorem initial_bound (t : Term V K) (F : Later K) (b : Bool)
    (h : t.verts.card ≤ 1) (u : Key (Ink K)) :
    (initial t F b u).length ≤ fanIn (Fintype.card V) (Fintype.card K) := by
  unfold initial
  calc
    _ ≤ Fintype.card (WeakOrder t.verts) := orderLine_bound _ _ _ _
    _ ≤ (t.verts.card+1)^t.verts.card := Sheets.order_bound _
    _ ≤ 2^1 := (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
      (Nat.pow_le_pow_right (by decide) h)
    _ ≤ _ := by
      rw [pow_one]
      unfold fanIn
      exact Nat.le_add_left 2 _

variable [Nonempty K]

theorem layout_bound (t : Term V K) (b : Bool) :
    (layout t b).length ≤ Extrema.capacity (Fintype.card V) (Fintype.card K) := by
  have h := table_length t (fun _ _ => False) b
  simp only [table,record,List.length_map] at h
  exact h

private theorem unary_bound (t : Term V K) (b : Bool) (i : Key (Ink K) → Names)
    (k : Test (Ink K)) :
    (unaryLine (layout t b) i k).length ≤ fanIn (Fintype.card V) (Fintype.card K) := by
  unfold unaryLine
  calc
    _ ≤ (layout t b).length := by
      apply single_bound
      intro u
      exact pair_bound _ _ _
    _ ≤ Extrema.capacity (Fintype.card V) (Fintype.card K) := layout_bound t b
    _ ≤ _ := by
      unfold fanIn
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 2)

private theorem union_bound (l r : Term V K) (b : Bool) (i j : Key (Ink K) → Names)
    (u : Key (Ink K)) :
    (unionLine l r b i j u).length ≤ fanIn (Fintype.card V) (Fintype.card K) := by
  unfold unionLine
  refine (jointLine_bound _ _ _ _ _ _ _).trans ?_
  refine (Nat.mul_le_mul (layout_bound l false)
    (Nat.mul_le_mul (layout_bound r true) (merged_orders l r))).trans ?_
  unfold fanIn
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)

-- The compiler constructs its batches for arbitrary colour types.
-- Use the same pointwise equality decisions even with a finite palette.
attribute [-instance] Fintype.decidablePiFintype

theorem assemble_bounds (t : Term V K) (F : Later K) (b : Bool) (p : Plan)
    (hp : Builder.Bounded p (fanIn (Fintype.card V) (Fintype.card K))) :
    Builder.Bounded (assemble t F b p).1 (fanIn (Fintype.card V) (Fintype.card K)) ∧
      (assemble t F b p).1.length ≤
        p.length + 2*t.nodes*Extrema.capacity (Fintype.card V) (Fintype.card K) := by
  have pos : 1 ≤ fanIn (Fintype.card V) (Fintype.card K) := by
    unfold fanIn
    exact (show 1 ≤ 2 by decide).trans (Nat.le_add_left 2 _)
  induction t generalizing F b p with
  | empty i =>
    let t := Term.empty (V := V) i
    simp only [assemble,Term.nodes]
    refine ⟨hp.batch_rows pos (initial_bound t F b (by simp [t,Term.verts])),?_⟩
    rw [Builder.batch_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (layout_bound t b)) p.length
  | leaf x i =>
    let t := Term.leaf x i
    simp only [assemble,Term.nodes]
    refine ⟨hp.batch_rows pos (initial_bound t F b (by simp [t,Term.verts])),?_⟩
    rw [Builder.batch_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (layout_bound t b)) p.length
  | fork l r il ir =>
    let left := assemble l F false p
    let right := assemble r F true left.1
    obtain ⟨pl,sl⟩ := il F false p hp
    obtain ⟨pr,sr⟩ := ir F true left.1 pl
    simp only [assemble,Term.nodes]
    exact ⟨pr.batch_rows pos (union_bound l r b left.2 right.2),
      append_node _ _ (siblings sl sr) (layout_bound (.fork l r) b)⟩
  | paint i j t ih =>
    let child := assemble t (pull F (Term.recode i j)) b p
    obtain ⟨ok,len⟩ := ih (pull F (Term.recode i j)) b p hp
    simp only [assemble,Term.nodes]
    exact ⟨ok.batch_rows pos (fun u =>
      unary_bound t b child.2 (paintTest t.verts (ink t b) (rename i j) u)),
      append_node _ _ len (layout_bound (.paint i j t) b)⟩
  | link i j t ih =>
    let child := assemble t (shadow F i j) b p
    obtain ⟨ok,len⟩ := ih (shadow F i j) b p hp
    simp only [assemble,Term.nodes]
    exact ⟨ok.batch_rows pos (fun u => unary_bound t b child.2 (linkTest t F b i j u)),
      append_node _ _ len (layout_bound (.link i j t) b)⟩

end HasseJump.Extrema.Program
