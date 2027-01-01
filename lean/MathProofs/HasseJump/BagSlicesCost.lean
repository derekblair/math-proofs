import MathProofs.HasseJump.BagSlicesMinimum
import MathProofs.HasseJump.BagBlocksGuardCost

/-! # Uniform generation of the boundary words and keys

No fixed constant is used for the cutoff. Unary padding of
(n+1)^(K+1) covers the whole enumeration and every intermediate list.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Transfer.Traversal
open Transfer (listBudget listBudget_bound pts_member)

theorem rows_length (n k : ℕ) : (rows n k).length ≤ (n+1)^k := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows,List.length_cons,List.length_flatMap]
    simp only [List.length_map]
    rw [sum_map_const,List.length_range,pow_succ',Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

private theorem row_size (n k : ℕ) (l : List ℕ) (m : l ∈ rows n k) :
    csize l ≤ k*(n+1)+1 := by
  induction k generalizing l with
  | zero =>
    rw [rows,List.mem_singleton] at m
    simp [m]
  | succ k ih =>
    rw [rows,List.mem_cons] at m
    rcases m with rfl | m
    · simp
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp m
    have := ih xs hxs
    have := List.mem_range.mp hx
    rw [csize_cons,csize_nat,Nat.add_mul,one_mul]
    omega

private def extend (n : ℕ) (xs : List (List ℕ)) :=
  [] :: (List.range n).flatMap fun i => xs.map (List.cons i)

private theorem fold_rows (n : ℕ) (l : List ℕ) :
    l.foldl (fun xs _ => extend n xs) [[]] = rows n l.length := by
  rw [fold_ticks]
  generalize l.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,rows] <;> rfl

variable {M : CostModel} {A : Type} [Code A]

theorem pts_rows {N K : A → ℕ} (n : PTS M N) (k : PTS M K)
    (pow : PolyIn (fun a => (N a+1)^(K a)) csize) :
    PTS M fun a => rows (N a) (K a) := by
  let X := ℕ × List (List ℕ) × ℕ
  have step : PTS M fun q : X => extend q.1 q.2.1 :=
    PTS.cons' (PTS.const []) (PTS.flatMap₂
      (F := fun (q : X) (i : ℕ) => q.2.1.map (List.cons i))
      (PTS.range' PTS.fst) (PTS.map₂ (F := fun (q : X × ℕ) (l : List ℕ) => q.2 :: l)
        PTS.fst.snd'.fst' (PTS.cons' PTS.fst.snd' PTS.snd)))
  have u : PolyIn N csize := n.2.mono fun _ => by simp
  have v : PolyIn K csize := k.2.mono fun _ => by simp
  have word := (v.mul (u.add (PolyIn.const 1))).add (PolyIn.const 1)
  have space : PolyIn (fun a => listBudget ((N a+1)^(K a)) (K a*(N a+1)+1)) csize :=
    ((pow.mul word).add pow).add (PolyIn.const 1)
  refine (pts_foldl_gen step n (PTS.const [[]]) (PTS.range' k) space ?_).of_eq fun a => ?_
  · intro a i _
    change csize (((List.range (K a)).take i).foldl (fun xs _ => extend (N a) xs) [[]]) ≤ _
    rw [fold_rows,List.length_take,List.length_range]
    have hi := min_le_right i (K a)
    apply listBudget_bound ((rows_length (N a) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi))
    intro l m
    exact (row_size _ _ _ m).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))
  · change rows (N a) (K a) = (List.range (K a)).foldl (fun xs _ => extend (N a) xs) [[]]
    rw [fold_rows,List.length_range]

abbrev Query := Poset × List ℕ × ℕ

theorem pts_label : PTS M fun q : Query => label q.1 q.2.1 q.2.2 := by
  have p : PTS M fun q : Query => q.1.code := PTS.fst.comp pts_posetCode
  have n := p.comp pts_N
  have g : PTS M fun q : Refinement.Args (Query × ℕ) =>
      coverRows q.1.1.1.code := pts_up (pts_up (p.comp pts_coverRows))
  have b : PTS M fun q : Refinement.Args (Query × ℕ) => q.1.1.2.1 := PTS.fst.fst'.snd'.fst'
  have edge := (pts_entry g PTS.snd.fst' PTS.snd.snd').or'
    (pts_entry g PTS.snd.snd' PTS.snd.fst')
  have outside := (pts_member b PTS.snd.fst').not'.and' (pts_member b PTS.snd.snd').not'
  have bit := (PTS.eq' PTS.snd.fst' PTS.snd.snd').or' (outside.and' edge)
  have cell := StrictPath.pts_cell (R := fun q : Query × ℕ => step q.1.1 q.1.2.1)
    bit (pts_up n) PTS.fst.snd'.snd' PTS.snd
  exact pts_maxList (PTS.filter₂ (P := fun q : Query =>
    StrictPath.cell (step q.1 q.2.1) q.1.code.N q.2.2) (PTS.range' n) cell)

theorem pts_entries {P : A → Poset} {B H : A → List ℕ} {I J : A → ℕ}
    (p : PTS M P) (b : PTS M B) (h : PTS M H) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => entries (P a) (B a) (H a) (I a) (J a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have old : PTS M fun q : A × ℕ => label (P q.1) (H q.1) q.2 :=
    ((pts_up p).pair ((pts_up h).pair PTS.snd)).comp pts_label
  have now : PTS M fun q : A × ℕ => label (P q.1) (B q.1) q.2 :=
    ((pts_up p).pair ((pts_up b).pair PTS.snd)).comp pts_label
  have free : PTS M fun q : A × ℕ =>
      !decide (q.2 ∈ B q.1) && !decide (q.2 ∈ H q.1) :=
    (pts_member (pts_up b) PTS.snd).not'.and' (pts_member (pts_up h) PTS.snd).not'
  have test := ((pts_up (PTS.eq' i n)).or' (PTS.eq' old (pts_up i)))
  exact (PTS.filter₂ (P := fun a => select (P a) (B a) (H a) (I a) (J a)) (PTS.range' n)
    ((free.and' test).and' (PTS.le' (pts_up j) now))).pair b

variable {P : A → Poset} {K : A → ℕ}

theorem pts_keys (p : PTS M P) (k : PTS M K)
    (pow : PolyIn (fun a => ((P a).code.N+1)^(K a+1)) csize) :
    PTS M fun a => keys (P a) (K a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have bs := pts_rows n (k.add (PTS.const 1)) pow
  have ids := PTS.range' (n.add (PTS.const 1))
  let X := A × List ℕ
  let Y := X × List ℕ
  let Z := Y × ℕ
  have block : PTS M fun q : Z => (List.range ((P q.1.1.1).code.N+1)).map
      fun j => entries (P q.1.1.1) q.1.1.2 q.1.2 q.2 j :=
    PTS.map₂ (F := fun (q : Z) j => entries (P q.1.1.1) q.1.1.2 q.1.2 q.2 j)
      (pts_up (pts_up (pts_up ids))) (pts_entries (pts_up (pts_up (pts_up (pts_up p))))
        PTS.fst.fst'.fst'.snd' PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd)
  have pair : PTS M fun q : Y => (List.range ((P q.1.1).code.N+1)).flatMap fun i =>
      (List.range ((P q.1.1).code.N+1)).map fun j => entries (P q.1.1) q.1.2 q.2 i j :=
    PTS.flatMap₂ (F := fun (q : Y) i => (List.range ((P q.1.1).code.N+1)).map
      fun j => entries (P q.1.1) q.1.2 q.2 i j) (pts_up (pts_up ids)) block
  let f := fun (a : A) b h => (List.range ((P a).code.N+1)).flatMap fun i =>
    (List.range ((P a).code.N+1)).map fun j => entries (P a) b h i j
  exact PTS.flatMap₂ (F := fun a b =>
    (rows (P a).code.N (K a+1)).flatMap (f a b)) bs
    (PTS.flatMap₂ (F := fun q : X => f q.1 q.2) (pts_up bs) pair)

end HasseJump.Frontier.Exact.Slices
