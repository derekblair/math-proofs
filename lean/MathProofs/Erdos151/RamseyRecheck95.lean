import MathProofs.Erdos151.RamseyForceBudget

/-! At equality the forced positions already exhaust the budget.
Test the shortened rows once more against independent subsets. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def kept95 (g xs : List ℕ) (a : ℕ) :=
  forcedBits g.length (tightTests g 7 xs) a

def again95 (g xs : List ℕ) :=
  let triples := (allRows g).filter fun z => [1115136,2130176,16787456].contains z.1
  triples.all fun z =>
    decide (z.2 + (xs.filter fun a => (kept95 g xs a).all fun i => !z.1.testBit i).length ≤ 8)

def price95 (g xs : List ℕ) :=
  let total := (xs.map (fun a => (kept95 g xs a).length)).sum
  decide (44 < total) || (decide (44 = total) && !again95 g xs)

def Recheck95 (g : List ℕ) : Prop :=
  ∀ xs ∈ survivors g 7 7 44 true, price95 g xs = true

theorem Recheck95.of_all {g : List ℕ}
    (ok : (survivors g 7 7 44 true).all (price95 g) = true) : Recheck95 g :=
  List.all_eq_true.mp ok

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {B : V → ℕ} {ws : List V}

private theorem exact95 (h : Thin G S 8) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (enc : CoversRows G S v g f B) (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    (eq : ∀ w ∈ neighborsIn G S v, (kept95 g (ws.map B) (B w)).length + 1 =
      (neighborsIn G S w).card) : again95 g (ws.map B) = true := by
  let keep := fun w => kept95 g (ws.map B) (B w)
  have full (w) (j : w ∈ neighborsIn G S v) :
      (keep w).toFinset.image f = neighborsIn G (dual G S v) w := by
    have sub : (keep w).toFinset.image f ⊆ neighborsIn G (dual G S v) w := by
      intro x u
      obtain ⟨i,a,rfl⟩ := mem_image.mp u
      exact forced_point (k := 7) h m r enc nd allW j (List.mem_toFinset.mp a)
    apply eq_of_subset_of_card_le sub
    have ran (i) (a : i ∈ (keep w).toFinset) : i < g.length :=
      List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1
    have inj : Set.InjOn f ↑(keep w).toFinset := fun i a l b => r.inj i (ran i a) l (ran l b)
    rw [card_image_of_injOn inj,List.toFinset_card_of_nodup
      (show (keep w).Nodup from List.nodup_range.filter _)]
    have e : (keep w).length + 1 = (neighborsIn G S w).card := eq w j
    rw [← h.row_size m j] at e
    omega
  unfold again95
  apply List.all_eq_true.mpr
  intro z l
  obtain ⟨T,sub,ind,card,c⟩ := r.all_sound (List.mem_filter.mp l).1
  let ys := ws.filter fun w => (keep w).all fun i => !z.1.testBit i
  have incl : ys.toFinset ⊆ neighborsIn G S v := by
    rw [← allW]
    exact fun _ i => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp i)).1
  have upper := missed (k := 7) h m sub ind incl (by
    intro w u
    rw [← full w (incl u)]
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨a,b,rfl⟩ := mem_image.mp j
    have d := List.mem_toFinset.mp b
    have no := List.all_eq_true.mp (List.mem_filter.mp (List.mem_toFinset.mp u)).2 a d
    have hit := (c a (List.mem_range.mp (List.mem_filter.mp d).1)).mpr i
    simp [hit] at no)
  rw [card,List.toFinset_card_of_nodup (show ys.Nodup from nd.filter _)] at upper
  rw [decide_eq_true_eq,List.filter_map,List.length_map]
  exact upper

variable [Fintype V]

theorem Recheck95.exclude (ok : Recheck95 g) (h : Thin G S 8) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) (num : (neighborsIn G S v).card = 7)
    (budget : mass G S ≤ mass G (dual G S v) + 2*(7+44)) : False := by
  choose! z mem cover cost using row_choice (k := 7) h m r true
  let p := fun w => charged g 7 true (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows G S v g f bits := cover
  have sum : (∑ w ∈ neighborsIn G S v, (p w).size) = 0 := sum_eq_zero fun _ _ => rfl
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p num sum
    (k := 7) (pool := (choices g true).map (charged g 7 true))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun _ _ => Nat.zero_le _) (disjoint_hits (k := 7) h m r enc)
  have found : ws.map bits ∈ survivors g 7 7 44 true :=
    List.mem_filter.mpr ⟨within_of_exact hit (Nat.zero_le _),respects_rows (k := 7) h m r enc nd allW⟩
  have bad := ok _ found
  let count := fun a => (kept95 g (ws.map bits) a).length
  change (decide (44 < ((ws.map bits).map count).sum) ||
    (decide (44 = ((ws.map bits).map count).sum) && !again95 g (ws.map bits))) = true at bad
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.map_map] at bad
  have each (w) (j : w ∈ neighborsIn G S v) : count (bits w) + 1 ≤ (neighborsIn G S w).card :=
    forced_length (k := 7) h m r enc nd allW j
  have total : (∑ w ∈ neighborsIn G S v, (count (bits w) + 1)) = rowsum G S v := by
    have bound := sum_le_sum each
    rw [← rowsum] at bound
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,num,← allW,List.sum_toFinset _ nd] at bound ⊢
    have := h.mass_split m
    change (44 < (ws.map (fun w => count (bits w))).sum ∨
      44 = (ws.map (fun w => count (bits w))).sum ∧ _) at bad
    omega
  have eq := (sum_eq_sum_iff_of_le each).mp total
  have pass := exact95 h m r enc nd allW eq
  rw [pass] at bad
  have bound := within_forced (k := 7) (t := 44) h m r num budget enc nd allW
  apply bound
  change decide (44 < ((ws.map bits).map count).sum) = true
  rw [decide_eq_true_eq,List.map_map]
  exact bad.resolve_right (fun j => by simp at j)

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
