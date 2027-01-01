import MathProofs.HasseJump.ExpressionRows
import MathProofs.HasseJump.PatternCost

/-! # Constructing and reading the numerical keys

The fold grows tables from right to left. With nonempty choices the number
of partial rows never exceeds the number of rows in the final table.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_shade : PTS M fun q : Row × ℕ => shade q.1 q.2 := by
  have h := Frontier.Residual.pts_first (M := M) (L := fun q : Row × ℕ => q.1.1)
    (P := fun q p => decide (p.1 = q.2)) PTS.fst.fst'
    (PTS.eq' PTS.snd.fst' PTS.fst.snd') (0,0)
  exact h.snd'.snd'

theorem pts_later : PTS M fun q : Row × ℕ × ℕ => later q.1 q.2.1 q.2.2 := by
  have eq : PTS M fun z : (Row × ℕ × ℕ) × ((ℕ × ℕ) × Bool) =>
      decide (z.2.1 = z.1.2) := by
    refine ((PTS.eq' PTS.snd.fst'.fst' PTS.fst.snd'.fst').and'
      (PTS.eq' PTS.snd.fst'.snd' PTS.fst.snd'.snd')).of_eq fun z => ?_
    apply Bool.eq_iff_iff.mpr
    simp [Prod.ext_iff]
  have h := Frontier.Residual.pts_first (M := M) (L := fun q : Row × ℕ × ℕ => q.1.2)
    (P := fun q p => decide (p.1 = q.2)) PTS.fst.snd' eq ((0,0),false)
  exact h.snd'.snd'

variable {X Y : Type}

private theorem count (ys : List Y) (xs : List X) :
    (enumerate ys xs).length = ys.length ^ xs.length := by
  induction xs with
  | nil => simp [enumerate]
  | cons x xs ih =>
    rw [enumerate,List.length_cons,pow_succ,← ih]
    generalize enumerate ys xs = rs
    induction rs with
    | nil => simp
    | cons r rs h => simp [h,Nat.add_mul,Nat.add_comm]

private def expand (ys : List Y) (rs : List (List (X × Y))) (x : X) :=
  rs.flatMap fun r => ys.map fun y => (x,y) :: r

private theorem fold_expand (ys : List Y) (xs : List X) :
    xs.foldl (expand ys) [[]] = enumerate ys xs.reverse := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [List.foldl_append,ih,enumerate,expand]

variable [Code X] [Code Y]

private theorem row_size (ys : List Y) (xs : List X) (r : List (X × Y))
    (m : r ∈ enumerate ys xs) :
    csize r ≤ csize xs + xs.length * (csize ys + 1) := by
  induction xs generalizing r with
  | nil =>
    rw [enumerate,List.mem_singleton] at m
    subst r
    simp
  | cons x xs ih =>
    rw [enumerate] at m
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have tail := ih _ ht
    have size := csize_le_of_mem hy
    rw [csize_cons,csize_prod,csize_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem table_size (ys : List Y) (xs : List X) :
    csize (enumerate ys xs) ≤
      ys.length ^ xs.length * (csize xs + xs.length * (csize ys + 1) + 1) + 1 := by
  have h := sum_map_le_of_mem (row_size ys xs)
  rw [csize_list,count,Nat.mul_add,mul_one]
  rw [count] at h
  exact Nat.succ_le_succ (Nat.add_le_add_right h _)

private theorem pts_expand :
    PTS M fun q : List Y × List (List (X × Y)) × X => expand q.1 q.2.1 q.2.2 := by
  let Q := List Y × List (List (X × Y)) × X
  have body : PTS M fun z : Q × List (X × Y) =>
      z.1.1.map fun y => (z.1.2.2,y) :: z.2 :=
    PTS.map₂ PTS.fst.fst' (PTS.cons' (PTS.fst.fst'.snd'.snd'.pair PTS.snd) PTS.fst.snd')
  exact PTS.flatMap₂ (F := fun (q : Q) r => q.1.map fun y => (q.2.2,y) :: r)
    PTS.snd.fst' body

private theorem take_reverse (xs : List X) (i : ℕ) :
    csize (xs.reverse.take i).reverse ≤ csize xs := by
  have rev (l : List X) : csize l.reverse = csize l := by simp [csize_list]
  have h := csize_append (xs.reverse.take i) (xs.reverse.drop i)
  rw [List.take_append_drop,rev,csize_list (xs.reverse.drop i)] at h
  rw [rev]
  omega

variable {A : Type} [Code A]

private theorem pts_enumerate {xs : A → List X} {ys : A → List Y}
    (x : PTS M xs) (y : PTS M ys) (live : ∀ a, 0 < (ys a).length)
    (power : PolyIn (fun a => (ys a).length ^ (xs a).length) csize) :
    PTS M fun a => enumerate (ys a) (xs a) := by
  have len : PolyIn (fun a => (xs a).length) csize := x.2.mono fun _ => length_le_csize _
  have width := (x.2.add (len.mul (y.2.add (PolyIn.const 1)))).add (PolyIn.const 1)
  refine (pts_foldl_gen pts_expand y (PTS.const [[]]) (Frontier.pts_reverse x)
    ((power.mul width).add (PolyIn.const 1)) ?_).of_eq fun a => ?_
  · intro a i _
    rw [fold_expand]
    apply (table_size _ _).trans
    have le : ((xs a).reverse.take i).reverse.length ≤ (xs a).length := by
      rw [List.length_reverse,List.length_take,List.length_reverse]
      exact min_le_right _ _
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (live a) le)
      (Nat.add_le_add_right (Nat.add_le_add (take_reverse _ _) (Nat.mul_le_mul_right _ le)) _)) _
  · rw [fold_expand,List.reverse_reverse]

theorem pts_rows {N K : A → ℕ} (n : PTS M N) (k : PTS M K)
    (p : PolyIn (fun x => capacity (N x) (K x)) csize) :
    PTS M fun x => rows (N x) (K x) := by
  have colors : PTS M fun x => 0 :: (List.range (K x)).map Nat.succ :=
    PTS.cons' (PTS.const 0) (PTS.map₂ (F := fun _ i => i+1) (PTS.range' k)
      (PTS.snd.add (PTS.const 1)))
  have coords := PTS.product' (PTS.range' k) (PTS.range' k)
  refine PTS.product' (pts_enumerate (PTS.range' n) colors (by simp) (p.mono ?_))
    (pts_enumerate coords (PTS.const [false,true]) (by simp) (p.mono ?_))
  · intro x
    simp only [List.length_cons,List.length_map,List.length_range,capacity]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  · intro x
    simp only [List.length_cons,List.length_nil,List.length_product,List.length_range,capacity]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))

theorem paintRows_length (n k : ℕ) : (paintRows n k).length = (k+1)^n := by
  simp only [paintRows,count,List.length_cons,List.length_map,List.length_range]

theorem pts_paintRows {N K : A → ℕ} (n : PTS M N) (k : PTS M K)
    (p : PolyIn (fun x => (K x+1)^(N x)) csize) :
    PTS M fun x => paintRows (N x) (K x) := by
  have colors : PTS M fun x => 0 :: (List.range (K x)).map Nat.succ :=
    PTS.cons' (PTS.const 0) (PTS.map₂ (F := fun _ i => i+1) (PTS.range' k)
      (PTS.snd.add (PTS.const 1)))
  refine pts_enumerate (PTS.range' n) colors (by simp) ?_
  simpa only [List.length_cons,List.length_map,List.length_range] using p

end HasseJump.Clique.Search.Coded
