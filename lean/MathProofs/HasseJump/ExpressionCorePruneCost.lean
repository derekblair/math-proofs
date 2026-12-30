import MathProofs.HasseJump.ExpressionCorePruneBuild

/-! # Polynomial costs of both scans

A failed elimination feeds the reverse scan the empty list. On every
other input, each intermediate tape builds a suffix of a valid plan.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Frontier.Transfer
open Frontier.Transfer.Traversal (fold_ticks)
open Slots.Syntax (encode_length OpCode Tape)
open Woods (State seed bound)

variable (d : Bool) {M : CostModel} {A : Type} [Code A] {P : A → Poset}
  {S : A → List ℕ} {I J K : A → ℕ}

private theorem pts_arc (p : PTS M P) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => arc d (P a) (I a) (J a) := by
  have g := (p.comp pts_posetCode).comp pts_coverRows
  exact (pts_entry g i j).or' ((PTS.const (!d)).and' (pts_entry g j i))

private theorem pts_agrees (p : PTS M P) (i : PTS M I) (j : PTS M J) (k : PTS M K) :
    PTS M fun a => agrees d (P a) (I a) (J a) (K a) :=
  (pts_beqBool (pts_arc d p i k) (pts_arc d p j k)).and'
    (pts_beqBool (pts_arc d p k i) (pts_arc d p k j))

private theorem pts_equalPair (p : PTS M P) (s : PTS M S) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => equalPair d (P a) (S a) (I a) (J a) :=
  (PTS.eq' i j).not'.and' (pts_allB s (pts_agrees d (pts_up p) (pts_up i) (pts_up j) PTS.snd))

theorem pts_mates (p : PTS M P) (s : PTS M S) (i : PTS M I) :
    PTS M fun a => mates d (P a) (S a) (I a) :=
  PTS.filter₂ (P := fun a => equalPair d (P a) (S a) (I a)) s
    (pts_equalPair d (pts_up p) (pts_up s) (pts_up i) PTS.snd)

theorem pts_choices (p : PTS M P) (s : PTS M S) :
    PTS M fun a => choices d (P a) (S a) := by
  have xs := Woods.pts_live p s
  have twins : PTS M fun q : A × ℕ => mates d (P q.1) (Woods.live (P q.1) (S q.1)) q.2 :=
    pts_mates d (pts_up p) (pts_up xs) PTS.snd
  exact PTS.filter₂ (P := fun a i => Woods.leaf (P a) (S a) i ||
    decide (0 < (mates d (P a) (Woods.live (P a) (S a)) i).length)) xs
    ((Woods.pts_leaf (pts_up p) (pts_up s) PTS.snd).or'
      (PTS.lt' (PTS.const 0) (PTS.length' twins)))

theorem pts_advance (p : PTS M P) (s : PTS M S) :
    PTS M fun a => advance d (P a) (S a) := by
  have cs := pts_choices d p s
  exact PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' cs))
    (PTS.append' s (PTS.cons' (PTS.getD' cs (PTS.const 0) 0) (PTS.const []))) s

theorem space (p : Poset) (t : ℕ) :
    csize ((advance d p)^[t] []) ≤ p.code.N * p.code.N + p.code.N + 1 := by
  obtain ⟨xs,eq,nd,_⟩ := suffix d p t []
  have len : xs.length ≤ p.code.N := by
    simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_univ xs.toFinset
  rw [eq,List.nil_append]
  refine (csize_le_of_entries (m := p.code.N) ?_).trans ?_
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt
  · rw [List.length_map]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _

theorem pts_order : PTS M (order d) := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have u : PolyIn (fun p : Poset => p.code.N) csize := n.2.mono fun _ => by simp
  have budget := ((u.mul u).add u).add (PolyIn.const 1)
  have op : PTS M fun q : Poset × List ℕ × ℕ => advance d q.1 q.2.1 :=
    pts_advance d PTS.fst PTS.snd.fst'
  refine (pts_foldl_gen op PTS.ident (PTS.const []) (PTS.range' n) budget ?_).of_eq fun p => ?_
  · intro p i _
    change csize (((List.range p.code.N).take i).foldl (fun s _ => advance d p s) []) ≤ _
    rw [fold_ticks]
    exact space d p _
  · change order d p = (List.range p.code.N).foldl (fun s _ => advance d p s) []
    rw [fold_ticks,List.length_range,order]

theorem pts_passes : PTS M (passes d) :=
  PTS.eq' (PTS.length' (pts_order d)) (pts_posetCode.comp pts_N)

def plan (p : Poset) := bif passes d p then order d p else []

theorem pts_plan : PTS M (plan d) :=
  PTS.cond' (pts_passes d) (pts_order d) (PTS.const [])

private theorem pts_duplicate {O : A → OpCode} (u : PTS M I) (v : PTS M J) (op : PTS M O) :
    PTS M fun a => duplicate (I a) (J a) (O a) := by
  have hit := (PTS.eq' op.fst' (PTS.const 1)).and' (PTS.eq' op.snd'.snd' u)
  exact PTS.cond' hit (PTS.cons' op (PTS.cons' ((PTS.const 1).pair (op.snd'.fst'.pair v))
    (PTS.const [(2,0,0)]))) (PTS.cons' op (PTS.const []))

theorem pts_put : PTS M fun q : Poset × State × ℕ => put d q.1 q.2.2 q.2.1 := by
  let A := Poset × State × ℕ
  have p : PTS M fun q : A => q.1 := PTS.fst
  have v : PTS M fun q : A => q.2.2 := PTS.snd.snd'
  have xs : PTS M fun q : A => q.2.1.1 := PTS.snd.fst'.fst'
  have w : PTS M fun q : A => q.2.1.2 := PTS.snd.fst'.snd'
  have ts := pts_mates d p (PTS.cons' v xs) v
  let twin := fun q : A => (mates d q.1 (q.2.2 :: q.2.1.1) q.2.2).getD 0 0
  have u : PTS M twin := PTS.getD' ts (PTS.const 0) 0
  have add := PTS.flatMap₂ (F := fun q : A => duplicate (twin q) q.2.2) w
    (pts_duplicate (pts_up u) (pts_up v) PTS.snd)
  exact PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' ts)) ((PTS.cons' v xs).pair add) Woods.pts_put

private theorem drop_thin {p : Poset} {xs : List (Fin p.code.N)}
    (h : Thin d p xs) (i : ℕ) : Thin d p (xs.drop i) := by
  induction i generalizing xs with
  | zero => simpa using h
  | succ i ih =>
    cases xs with
    | nil => exact True.intro
    | cons x xs => exact ih h.2

theorem build_size (p : Poset) (i : ℕ) :
    csize (build d p ((plan d p).drop i)) ≤ bound p.code.N := by
  have data : ∃ xs : List (Fin p.code.N), xs.map Fin.val = plan d p ∧ xs.Nodup ∧ Thin d p xs := by
    unfold plan
    cases e : passes d p with
    | false => exact ⟨[],rfl,List.nodup_nil,True.intro⟩
    | true =>
      obtain ⟨xs,eq,nd,_,thin⟩ := listed d p e
      exact ⟨xs,eq,nd,thin⟩
  obtain ⟨xs,e,nd,thin⟩ := data
  have short : (xs.drop i).Nodup := nd.sublist (List.drop_sublist _ _)
  obtain ⟨t,h⟩ := rebuild short (drop_thin d thin i)
  have len : (xs.drop i).length ≤ p.code.N := by
    simpa [List.toFinset_card_of_nodup short] using Finset.card_le_univ (xs.drop i).toFinset
  rw [← e,← List.map_drop,h.code,csize_prod,bound]
  refine Nat.add_le_add_right (Nat.add_le_add (listBudget_bound ?_ ?_)
    (listBudget_bound ?_ (fun _ m => instruction (t := t) m))) _
  · rw [List.length_map]
    exact len
  · intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    rw [csize_nat]
    exact x.isLt
  · refine (encode_length Fin.val Fin.val t).le.trans ?_
    exact h.size.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 len) _)

theorem pts_build : PTS M fun p => build d p (plan d p) := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have u : PolyIn (fun p : Poset => p.code.N) csize := n.2.mono fun _ => by simp
  have len := ((PolyIn.const 5).mul u).add (PolyIn.const 1)
  have width := ((PolyIn.const (2*3)).add u).add (PolyIn.const 9)
  have a := ((u.mul u).add u).add (PolyIn.const 1)
  have b := ((len.mul width).add len).add (PolyIn.const 1)
  have cap : PolyIn (fun p : Poset => bound p.code.N) csize := (a.add b).add (PolyIn.const 1)
  refine (pts_foldl_gen (pts_put d) PTS.ident (PTS.const seed) (Frontier.pts_reverse (pts_plan d))
    cap ?_).of_eq fun p => ?_
  · intro p i _
    change csize (((plan d p).reverse.take i).foldl (fun s v => put d p v s) seed) ≤ _
    rw [List.take_reverse,List.foldl_reverse]
    exact build_size d p _
  · rw [build,List.foldr_eq_foldl_reverse] <;> rfl

end HasseJump.Clique.Search.Cores.Prune
