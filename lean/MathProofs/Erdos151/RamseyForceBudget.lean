import MathProofs.Erdos151.RamseyForcePoint

/-! Sum the forced entries over the actual neighbors of the root.
The maximal-row search orders these neighbors with multiplicity. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {k d t : ℕ} {gs : Family}

theorem within_forced (h : Thin G S (k+1)) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (num : (neighborsIn G S v).card = d)
    (budget : mass G S ≤ mass G (dual G S v) + 2*(d+t))
    {B : V → ℕ} (enc : CoversRows G S v g f B)
    {ws : List V} (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v) :
    costly g k t (ws.map B) ≠ true := by
  let count := fun a => (forcedBits g.length (tightTests g k (ws.map B)) a).length
  have each (w) (j : w ∈ neighborsIn G S v) : count (B w) + 1 ≤ (neighborsIn G S w).card :=
    forced_length h m r enc nd allW j
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,num,← rowsum] at total
  have low : (∑ w ∈ neighborsIn G S v, count (B w)) ≤ t := by
    have := h.mass_split m
    omega
  rw [← allW,List.sum_toFinset _ nd] at low
  intro bad
  change decide (t < ((ws.map B).map count).sum) = true at bad
  rw [decide_eq_true_eq,List.map_map] at bad
  exact (not_lt_of_ge low) bad

theorem Costly.exclude (ok : Costly g k d t) (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) (num : (neighborsIn G S v).card = d)
    (budget : mass G S ≤ mass G (dual G S v) + 2*(d+t)) : False := by
  choose! z mem cover cost using row_choice h m r true
  let p := fun w => charged g k true (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows G S v g f bits := cover
  have sum : (∑ w ∈ neighborsIn G S v, (p w).size) = 0 := sum_eq_zero fun _ _ => rfl
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p num sum
    (k := k) (pool := (choices g true).map (charged g k true))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun _ _ => Nat.zero_le _) (disjoint_hits h m r enc)
  have found : ws.map bits ∈ survivors g k d t true :=
    List.mem_filter.mpr ⟨within_of_exact hit (Nat.zero_le _),respects_rows h m r enc nd allW⟩
  exact within_forced h m r num budget enc nd allW (ok _ found)

theorem Forced.exclude {q c : ℕ} (ok : Forced gs k d t) (known : Known V k q c gs)
    (h : Thin G S (k+1)) (m : v ∈ S) (num : (neighborsIn G S v).card = d)
    (size : (dual G S v).card = q) (massQ : mass G (dual G S v) = 2*c)
    (budget : mass G S ≤ 2*(c+d+t)) : False := by
  obtain ⟨a,i,F,r⟩ := known (h.away m) size massQ
  exact (ok a i).exclude h m r num (by omega)

end Erdos151.ActiveCuts.RowMasks.CutSearch
