import HasseSystemTime

/-! Reuse the accepted-offset sweep to compute the square system's
order. Park the outer cell's digits for the duration of the count. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r n : ℕ} {s : Store Reg}

def count (M r j : ℕ) := (bankOrder M r j).length * M

theorem count_eq (cols : Fin n ≃ Unknown (Alphabet r) (Fin M)) :
    count M r ((M+1)^r) = n := by
  let U := OffsetLE (Alphabet r) (Fintype.card (Fin M))
  let e : U ↪ (Alphabet r → ℕ) := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (bankOrder M r ((M+1)^r)).toFinset = Finset.univ.map e := by
    ext a
    rw [List.mem_toFinset,bankComplete,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨a,by simpa using h⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨x,_,rfl⟩
      simpa [e] using x.property
  have len := congrArg Finset.card eq
  have unique := bankUnique (M := M) (r := r) ((M+1)^r) le_rfl
  rw [List.toFinset_card_of_nodup unique,Finset.card_map,Finset.card_univ] at len
  have card := Fintype.card_congr cols
  rw [Fintype.card_fin,Fintype.card_prod] at card
  unfold count
  rw [len,Nat.mul_comm]
  exact (congrArg (fun k => k * Fintype.card U) (Fintype.card_fin M).symm).trans card.symm

def addSlots : Flow Reg := copyAll (work 10) (work 40) tmp

theorem count_exact (h : SweepReady M r s) (ht : s tmp = []) (he : s (work 40) = []) :
    Runs (bankSweep addSlots) s (s[work 40 ↦ unary (count M r ((M+1)^r))])
      (bankTicks M r (fun _ => 2*M+2)) := by
  let v := fun j => s[work 40 ↦ unary (count M r j)]
  have ready (j) : SweepReady M r (v j) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 40 := by omega
    simp [v,ne,h.scratch i lo hi]
  have start : v 0 = s := by
    simp only [v,count,bankOrder,List.length_nil,Nat.zero_mul,unary_zero]
    rw [← he,Function.update_eq_self]
  refine Layout.changeEnds (bankSweep_exact (M := M) (r := r) (p := addSlots) (c := fun _ => 2*M+2) v
    (fun j _ => ready j) ?_ ?_) start rfl
  · intro j _ ok
    let z := visiting (v j) (tuple M r j)
    have run := copyAll_runs (X := work 10) (Y := work 40) (T := tmp)
      (by decide) (by decide) (by decide) (s := z) ht
    rw [show z (work 10) = unary M from h.bound,reverse_unary,length_unary,
      show z (work 40) = unary (count M r j) from rfl,← unary_add] at run
    have next : count M r (j+1) = M + count M r j := by
      simp only [count,bankOrder,ite_eq_left ok,List.length_cons,Nat.succ_mul]
      omega
    refine run.congr ?_ rfl
    funext i
    by_cases hi : i = work 40
    · subst i; rw [← next]; rfl
    simp [z,v,visiting,Function.update_apply,hi]
  · intro j _ bad
    simp [v,count,bankOrder,bad]

theorem count_runs (h : SweepReady M r s) (ht : s tmp = []) (he : s (work 40) = []) :
    RunsLE (bankSweep addSlots) s (s[work 40 ↦ unary (count M r ((M+1)^r))])
      (sweepTime M r (2*M+2)) := by
  exact (count_exact h ht he).le (bankTicks_le fun _ _ _ => le_rfl)

def measure : Flow Reg := .seq park (.seq (bankSweep addSlots) recallTuple)

def measureCost (M r : ℕ) :=
  2*(r*M+r)+2 + (sweepTime M r (2*M+2) + 2*(r*(2*(r*M)+4)+r+2))

def measureTicks (M r j : ℕ) :=
  let xs := tuple M r j
  2*(xs.sum+r)+2 + (bankTicks M r (fun _ => 2*M+2) + 2*seekTicks xs r)

theorem measure_exact (cols : Fin n ≃ Unknown (Alphabet r) (Fin M))
    (h : SweepReady M r s) (ht : s tmp = []) (he : s (work 40) = []) (j : ℕ) :
    Runs measure (visiting s (tuple M r j))
      ((visiting s (tuple M r j))[work 40 ↦ unary n]) (measureTicks M r j) := by
  let xs := tuple M r j
  have len : xs.length = r := length_unrank _ _ _
  have ready : SweepReady M r (parked s xs) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 19 := by omega
    simp [parked,ne,h.scratch i lo hi]
  let v := s[work 40 ↦ unary n]
  have ready' : SweepReady M r v := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 40 := by omega
    simp [v,ne,h.scratch i lo hi]
  have r1 := park_runs h xs
  have r2 := count_exact ready ht he
  have eq : (parked s xs)[work 40 ↦ unary n] = parked v xs := by
    funext i
    by_cases hi : i = work 40
    · subst i; rfl
    simp [v,parked,Function.update_apply,hi,show (19 : Fin 512) ≠ 40 by decide]
  rw [count_eq cols,eq] at r2
  have r3 := recall_exact ready' xs len
  rw [len] at r1
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  · funext i
    by_cases hi : i = work 40
    · subst i; rfl
    simp [xs,visiting,v,Function.update_apply,hi]

theorem measureTicks_le (M r j : ℕ) : measureTicks M r j ≤ measureCost M r := by
  have a := sum_tuple_le M r j
  have b : bankTicks M r (fun _ => 2*M+2) ≤ sweepTime M r (2*M+2) :=
    bankTicks_le fun _ _ _ => le_rfl
  have c := seekTicks_le (tuple M r j) r
  change seekTicks (tuple M r j) r ≤ r*(2*(tuple M r j).sum+4)+r+2 at c
  simp only [measureTicks,measureCost]
  exact Nat.add_le_add (by omega) (Nat.add_le_add b
    (Nat.mul_le_mul_left 2 (c.trans (by gcongr))))

theorem measure_runs (cols : Fin n ≃ Unknown (Alphabet r) (Fin M))
    (h : SweepReady M r s) (ht : s tmp = []) (he : s (work 40) = []) (j : ℕ) :
    RunsLE measure (visiting s (tuple M r j))
      ((visiting s (tuple M r j))[work 40 ↦ unary n]) (measureCost M r) := by
  exact (measure_exact cols h ht he j).le (measureTicks_le M r j)

end HasseCounting.Stack.SampleSweep.SystemTables
