import MathProofs.DyadicRank.MomentKeyList

/-! A bit per role selects its side. A digit per active role
selects its report. No sorting or duplicate elimination follows
either list construction. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset
variable {I V : Type} [DecidableEq I] {n : ℕ}

def allVectors [Fintype I] [Fintype V] (v : V) : List (I → V) × ℕ :=
  vectors univ.toList v univ.toList

theorem all_mem [Fintype I] [Fintype V] (v : V) (f : I → V) :
    f ∈ (allVectors v).1 := by
  obtain ⟨g,hg,he⟩ := vectors_cover (univ : Finset V).toList v univ.toList f
    (fun y => mem_toList.mpr (mem_univ y))
  have h : g = f := funext fun i => he i (mem_toList.mpr (mem_univ i))
  exact h ▸ hg

theorem all_length [Fintype I] [Fintype V] (v : V) :
    (allVectors (I := I) v).1.length = Fintype.card V ^ Fintype.card I := by
  rw [allVectors,vectors_length,length_toList,length_toList,card_univ,card_univ]

theorem all_updates [Fintype I] [Fintype V] (v : V) :
    (allVectors (I := I) v).2 ≤ Fintype.card I * (allVectors (I := I) v).1.length := by
  have hp : 0 < (univ : Finset V).toList.length :=
    List.length_pos_of_mem (mem_toList.mpr (mem_univ v))
  have hx := updates univ.toList v (univ : Finset I).toList hp
  rw [length_toList,card_univ] at hx
  exact hx

def pick (A : Finset I) (f : ↥A → Bool) :=
  A.filter fun i => (if hi : i ∈ A then f ⟨i,hi⟩ else false) = true

def splits (A : Finset I) := (allVectors (I := ↥A) false).1.map (pick A)

theorem splits_perm (A : Finset I) : (splits A).Perm A.powerset.toList := by
  refine list_exact _ _ ?_ ?_
  · intro B hb
    let f : ↥A → Bool := fun i => decide (i.val ∈ B)
    refine List.mem_map.mpr ⟨f,all_mem false f,?_⟩
    ext i
    by_cases hi : i ∈ A
    · simp [pick,f,hi]
    · have hn : i ∉ B := fun h => hi (mem_powerset.mp hb h)
      simp [pick,hi,hn]
  · rw [splits,List.length_map,all_length,Fintype.card_bool,Fintype.card_coe,card_powerset]

def tuples (S : Finset (Key n)) (B C : Finset I) : List (Tuple S B C) :=
  if h : none ∈ S then (allVectors (I := ↥(B ∪ C)) (⟨none,h⟩ : ↥S)).1 else []

theorem tuples_perm {S : Finset (Key n)} (hs : none ∈ S) (B C : Finset I) :
    (tuples S B C).Perm (univ : Finset (Tuple S B C)).toList := by
  rw [tuples,dite_eq_left hs]
  refine list_exact _ _ (fun f _ => all_mem _ f) ?_
  rw [all_length,card_univ,Tuple,Fintype.card_fun]

end DyadicRank.MomentKey
