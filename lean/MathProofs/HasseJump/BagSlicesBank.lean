import MathProofs.HasseJump.BagSlicesAdaptive

/-! # Writing the complete table at the optimum width

Both boundary words range independently, even when many pairs give
the same key. The lower bound charges those occurrences in the output.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Transfer.Traversal

def finalTable (P : Poset) :=
  let K := ceiling (guess P.code)
  table P K (least P K) (P.code.N+1)

private theorem flat_length {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem keys_length (P : Poset) (K : ℕ) :
    (keys P K).length = (rows P.code.N (K+1)).length *
      ((rows P.code.N (K+1)).length * ((P.code.N+1)*(P.code.N+1))) := by
  let bs := rows P.code.N (K+1)
  let ids := List.range (P.code.N+1)
  have len : ids.length = P.code.N+1 := List.length_range
  change (bs.flatMap fun b => bs.flatMap fun h => ids.flatMap fun i =>
    ids.map fun j => entries P b h i j).length =
      bs.length * (bs.length * ((P.code.N+1)*(P.code.N+1)))
  rw [← len]
  apply flat_length
  intro b
  apply flat_length
  intro h
  apply flat_length
  intro i
  exact List.length_map _

private theorem rows_lower (n k : ℕ) : n^k ≤ (rows n k).length := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows,List.length_cons,List.length_flatMap]
    simp only [List.length_map]
    rw [sum_map_const,List.length_range,pow_succ']
    exact (Nat.mul_le_mul_left n ih).trans (Nat.le_succ _)

theorem final_wide (P : Poset) (hn : 2 ≤ P.code.N) :
    (P.code.N+1)^(treewidth (HasseAdj P.code.rel)+1) ≤ (finalTable P).length := by
  let K := ceiling (guess P.code)
  have hi : treewidth (HasseAdj P.code.rel) ≤ K :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have square : P.code.N+1 ≤ P.code.N * P.code.N := by
    have := Nat.mul_le_mul_left P.code.N hn
    omega
  have room := rows_lower P.code.N (K+1)
  change _ ≤ (table P K (least P K) (P.code.N+1)).length
  rw [table_length,keys_length]
  calc
    _ ≤ (P.code.N+1)^(K+1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hi)
    _ ≤ (P.code.N * P.code.N)^(K+1) := Nat.pow_le_pow_left square _
    _ = P.code.N^(K+1) * P.code.N^(K+1) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul room (room.trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))

private theorem run_at (M : CostModel) :
    ∃ time, M.Runs (fun q : Poset × ℕ =>
      table q.1 q.2 (least q.1 q.2) (q.1.code.N+1)) time ∧
      PolyIn time (fun q => (q.1.code.N+1)^(q.2+1) + csize q) := by
  let B := fun q : Poset × ℕ => q.1.code.N+1
  let E := fun q : Poset × ℕ => q.2+1
  have b : PTS M B := ((PTS.fst.comp pts_posetCode).comp pts_N).add (PTS.const 1)
  have e : PTS M E := PTS.snd.add (PTS.const 1)
  have v : PTS M fun x : PowerPad B E => x.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun x : PowerPad B E => B x.val.1 ^ E x.val.1) csize :=
    v.snd'.2.mono fun x => x.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  have k := pts_least v.fst'.fst' v.fst'.snd' power
  exact unpadPower (f := fun q : Poset × ℕ =>
    table q.1 q.2 (least q.1 q.2) (q.1.code.N+1)) b e
    (pts_table v.fst'.fst' v.fst'.snd' k power)

theorem final_time (M : CostModel) :
    ∃ time, M.Runs finalTable time ∧ PolyIn time (fun P =>
      let w := treewidth (HasseAdj P.code.rel)
      Q (universeIndex w) + (P.code.N+1)^(5*(w+1)+1) + P.code.N) := by
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨z,right,hz⟩ := run_at M
  obtain ⟨a,copy,ha⟩ := (PTS.ident (M := M) (α := Poset)).1
  have lim : PTS M ceiling := (PTS.const 5).mul (PTS.ident.add (PTS.const 1))
  obtain ⟨b,scale,hb⟩ := lim.1
  let w := fun P : Poset => treewidth (HasseAdj P.code.rel)
  let R := fun P : Poset => Q (universeIndex (w P))
  let D := fun P : Poset => (P.code.N+1)^(ceiling (w P)+1)
  let s := fun P : Poset => R P + D P + P.code.N
  let pack := fun P : Poset => (P,ceiling (guess P.code))
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun P => by unfold s; omega
  have r : PolyIn R s := self.mono fun P => by unfold s; omega
  have d : PolyIn D s := self.mono fun P => by unfold s; omega
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have g : PolyIn v s := by
    refine PolyIn.comp (f := fun P : Poset => P) hv (((r.add r).add order).mono fun P => ?_)
    exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _
  have init : PolyIn a s := PolyIn.comp (f := fun P : Poset => P) ha order
  have t : PolyIn (fun P => csize (guess P.code)) s :=
    (r.add (PolyIn.const 1)).mono fun P => by
      rw [csize_nat]
      exact Nat.succ_le_succ (guess_budget P).2.2
  have scaled := PolyIn.comp (f := fun P : Poset => guess P.code) hb t
  have limit := PolyIn.comp (f := fun P : Poset => guess P.code) lim.2 t
  have final : PolyIn (fun P => z (pack P)) s := by
    refine PolyIn.comp (f := pack) hz
      ((d.add ((order.add limit).add (PolyIn.const 1))).mono fun P => ?_)
    change (P.code.N+1)^(ceiling (guess P.code)+1) + csize (P,ceiling (guess P.code)) ≤
      (P.code.N+1)^(ceiling (w P)+1) + (csize P + csize (ceiling (guess P.code)) + 1)
    rw [csize_prod]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.succ_le_succ (Nat.mul_le_mul_left 5 (Nat.succ_le_succ (guess_spec P).1)))) _
  have run := M.comp (M.pair copy (M.comp search scale)) right
  exact ⟨_,run,
    (init.add (g.add scaled)).add final⟩

end HasseJump.Frontier.Exact.Slices
