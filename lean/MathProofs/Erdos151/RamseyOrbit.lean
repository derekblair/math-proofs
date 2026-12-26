import MathProofs.Erdos151.RamseyOpenings

/-! Six explicit permutations suffice. We need neither a classification
of the automorphisms nor uniqueness of the selected representative. -/
open Finset
namespace Erdos151

def rotations34 : List (List (Fin 34)) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33],
   [9,5,11,12,18,13,3,21,22,20,24,23,6,1,8,15,4,10,16,7,0,19,14,2,17,25,31,32,28,26,27,29,30,33],
   [20,13,23,6,16,1,12,19,14,0,17,2,3,5,22,15,18,24,4,21,9,7,8,11,10,25,29,30,28,31,32,26,27,33],
   [26,19,4,24,11,7,10,13,30,31,3,18,17,21,32,25,2,6,23,5,29,1,27,16,12,15,9,14,33,0,22,20,8,28],
   [29,21,16,10,2,19,17,5,32,26,6,4,24,7,27,25,23,12,11,1,31,13,30,18,3,15,0,22,33,20,8,9,14,28],
   [31,7,18,17,23,21,24,1,27,29,12,16,10,19,30,25,11,3,2,13,26,5,32,4,6,15,20,8,33,9,14,0,22,28]]

def rotate34 (r : List (Fin 34)) (x : Fin 34) := r.getD x.val 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem rotationFacts : ∀ r ∈ rotations34, ∀ x y,
    (rotate34 r x = rotate34 r y → x = y) ∧
    bitGraph 34 base34 x y = bitGraph 34 base34 (rotate34 r x) (rotate34 r y) := by
  decide +kernel

def matches34 (F G : List (Fin 34 × Fin 34)) (r : List (Fin 34)) : Bool :=
  let f := rotate34 r
  decide (((bothWays F).map (Prod.map f f)).toFinset = (bothWays G).toFinset)

theorem Excluded34.transport {F G : List (Fin 34 × Fin 34)} {r : List (Fin 34)}
    (good : Excluded34 G) (m : r ∈ rotations34) (ok : matches34 F G r = true) :
    Excluded34 F := by
  intro X v copy
  let f := rotate34 r
  have inj : Function.Injective f := fun _ _ => (rotationFacts r m _ _).1
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  apply good X (p.symm.trans v)
  intro x y
  obtain ⟨u,rfl⟩ := p.surjective x
  obtain ⟨w,rfl⟩ := p.surjective y
  rw [Equiv.trans_apply,Equiv.trans_apply,p.symm_apply_apply,p.symm_apply_apply,
    ← copy,mem_moreEdges,mem_moreEdges,(rotationFacts r m u w).2]
  apply or_congr Iff.rfl
  rw [← List.mem_toFinset,← of_decide_eq_true ok,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,t,e⟩
    have ea : a = u := inj (congrArg Prod.fst e)
    have eb : b = w := inj (congrArg Prod.snd e)
    exact ea ▸ eb ▸ t
  · exact fun t => ⟨(u,w),t,rfl⟩

def repeatedEnd : List (Fin 34) → Option (Fin 34)
  | [] => none
  | x :: xs => if xs.contains x then some x else repeatedEnd xs

def overflow34 (F : List (Fin 34 × Fin 34)) : Bool :=
  match repeatedEnd (F.flatMap fun e => [e.1,e.2]) with
  | none => false
  | some x => decide (8 < (univ.filter fun y => moreEdges34 F x y = true).card)

theorem overflow34_sound {F : List (Fin 34 × Fin 34)} (over : overflow34 F = true) :
    Excluded34 F := by
  intro X p c L
  unfold overflow34 at over
  split at over
  · contradiction
  rename_i x _
  cases h : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have r := residual_of_layer h
    have bound := r.cap (X (p x)) (fun y m => (r.edge _ _ m).2)
    have sub : (univ.filter (fun y => moreEdges34 F x y = true)).image p ⊆ X (p x) := by
      intro y m
      obtain ⟨z,a,rfl⟩ := mem_image.mp m
      exact (c x z).mp (mem_filter.mp a).2
    have t := (card_le_card sub).trans bound
    rw [card_image_of_injective _ p.injective] at t
    exact (Nat.not_lt_of_le t (of_decide_eq_true over)).elim

def coversExtras (catalog : List (List (Fin 34 × Fin 34))) (n : ℕ) :=
  (openings34.sublistsLen n).all fun F =>
    overflow34 F || rotations34.any fun r => catalog.any fun G => matches34 F G r

theorem coversExtras_sound {C : List (List (Fin 34 × Fin 34))} {n : ℕ}
    (all : ∀ G ∈ C, Excluded34 G) (c : coversExtras C n = true)
    {F : List (Fin 34 × Fin 34)} (s : F.Sublist openings34) (l : F.length = n) :
    Excluded34 F := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c F
    (List.mem_sublistsLen.mpr ⟨s,l⟩)) with over|found
  · exact overflow34_sound over
  · obtain ⟨r,m,u⟩ := List.any_eq_true.mp found
    obtain ⟨G,h,t⟩ := List.any_eq_true.mp u
    exact (all G h).transport m t

end Erdos151
