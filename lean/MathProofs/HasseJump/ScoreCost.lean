import MathProofs.HasseJump.Cost
import MathProofs.HasseJump.Steps

/-!
# Bit costs for the arithmetic on candidate scores

The input to an entry is the list of compatible score pairs, already filtered
by state. A selected arc contributes a pair of the previous score and its
weight. An unselected arc contributes a pair with second component zero.
-/
namespace HasseJump
open HasseTreedepth Param

variable (M : CostModel)

private theorem runs_maxStep :
    ∃ c, M.Runs (fun q : Unit × ℕ × ℕ => max q.2.1 q.2.2)
      fun q => c + Op.cost q.2.1 q.2.2 := by
  obtain ⟨a, ha⟩ := M.snd (α := Unit) (β := ℕ × ℕ)
  obtain ⟨b, hb⟩ := M.fst (α := ℕ) (β := ℕ)
  obtain ⟨c, hc⟩ := M.snd (α := ℕ) (β := ℕ)
  have h := M.branch (M.comp ha M.le) (M.comp ha hc) (M.comp ha hb)
  refine ⟨a + (a + c) + (a + b), M.mono (M.of_eq h ?_) ?_⟩
  · intro q
    by_cases hq : q.2.1 ≤ q.2.2
    · simp [hq]
    · simp [hq, Nat.max_eq_left (Nat.le_of_not_le hq)]
  · intro q
    omega

/-- Every comparison in the fold uses at most the bit width of the maximum. -/
theorem runs_maxList_bits :
    ∃ c, M.Runs maxList fun l =>
      c + l.length * (c + (2 * (maxList l).size + 1) ^ 2) + l.length + 1 := by
  obtain ⟨a, ha⟩ := runs_maxStep M
  obtain ⟨b, hb⟩ := M.const (α := List ℕ) ()
  obtain ⟨c, hc⟩ := M.const (α := List ℕ) (0 : ℕ)
  obtain ⟨d, hd⟩ := M.ident (α := List ℕ)
  have h := M.comp (M.pair hb (M.pair hc hd)) (M.foldl ha)
  refine ⟨a + b + c + d, M.mono h ?_⟩
  intro l
  have step : ∀ p ∈ foldAccs max 0 l,
      a + Op.cost p.1 p.2 ≤ a + b + c + d + (2 * (maxList l).size + 1) ^ 2 := by
    intro p hp
    have h1 := foldAccs_induct (f := max) (P := fun n => n ≤ maxList l)
      (Nat.zero_le _) (fun _ hx _ hy => max_le hy (le_maxList_of_mem hx)) p hp
    have h2 : p.2 ∈ l := by
      rw [← foldAccs_snd max 0 l]
      exact List.mem_map_of_mem hp
    have s := Nat.size_le_size h1
    have t := Nat.size_le_size (le_maxList_of_mem h2)
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have bound := sum_map_le_of_mem step
  rw [foldAccs_length] at bound
  change b + (c + d) + (((foldAccs max 0 l).map
    fun p => a + Op.cost p.1 p.2).sum + l.length + 1) ≤ _
  omega

def bestSum (l : List (ℕ × ℕ)) := maxList (l.map fun p => p.1 + p.2)

/-- Including the additions, the arithmetic is linear in the number of
candidate pairs and quadratic in the bit width of the best sum. -/
theorem runs_bestSum_bits :
    ∃ c d, M.Runs bestSum fun l =>
      let t := (2 * (bestSum l).size + 1) ^ 2
      c * (l.length * t + l.length + 1) + (d + l.length * (d + t) + l.length + 1) := by
  obtain ⟨c, hc⟩ := M.mapList (M.arith Op.add)
  obtain ⟨d, hd⟩ := runs_maxList_bits M
  have run := M.comp hc hd
  refine ⟨c, d, M.mono run ?_⟩
  intro l
  have step : ∀ p ∈ l, Op.cost p.1 p.2 ≤ (2 * (bestSum l).size + 1) ^ 2 := by
    intro p hp
    have h : p.1 + p.2 ≤ bestSum l := le_maxList_of_mem (List.mem_map_of_mem hp)
    have s := Nat.size_le_size (show p.1 ≤ bestSum l by omega)
    have t := Nat.size_le_size (show p.2 ≤ bestSum l by omega)
    exact Nat.pow_le_pow_left (by omega) 2
  simp only [Op.eval, List.length_map]
  exact Nat.add_le_add (Nat.mul_le_mul_left c (Nat.add_le_add_right
    (Nat.add_le_add_right (sum_map_le_of_mem step) _) _)) le_rfl

def joinPairs (T T' : Table) (s : State) : List (ℕ × ℕ) :=
  T.flatMap fun e =>
    (T'.filter fun e' => compat e.1 e'.1 && stateEq (merge e.1 e'.1) s).map fun e' => (e.2, e'.2)

def arcPairs (gain pa pb : ℕ) (T : Table) (s : State) : List (ℕ × ℕ) :=
  ((arcValsU pa pb T s).map fun x => (x, 0)) ++
  (T.filter fun e =>
    stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ && s.ib.getD pb false &&
      s.ob.getD pa false && (e.1.g.getD pa 0 == e.1.g.getD pb 0)).map fun e => (e.2, gain)

theorem bestSum_join (T T' : Table) (s : State) :
    bestSum (joinPairs T T' s) = maxList (joinCands T T' s) := by
  simp [bestSum, joinPairs, joinCands, List.map_flatMap, Function.comp_def]

theorem bestSum_arc (gain pa pb : ℕ) (T : Table) (s : State) :
    bestSum (arcPairs gain pa pb T s) =
      maxList (arcValsU pa pb T s ++ arcValsS gain pa pb T s) := by
  simp [bestSum, arcPairs, arcValsS, Function.comp_def]

end HasseJump
