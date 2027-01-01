import MathProofs.Erdos151.RamseyPocket91Test
import MathProofs.Erdos151.RamseyCopy67Bridge
import MathProofs.Erdos151.RamseyRemaining

/-! Independent domination in every triangle-free spanning extension of the
reference. Test independence on the reference and domination on the larger
relation allowing all edges with no common neighbor. The two relaxations
work simultaneously, without a budget on the new edges. -/
open Finset
namespace Erdos151
namespace Contact100

abbrev V := Fin 34

/-- Closed neighborhoods allowing even mutually incompatible additions. -/
private def masks : List ℕ :=
  [0x3c03000b, 0x40c41893, 0x466a0a4, 0xc044e009, 0xaa022d2,
    0x8a54264, 0x104508170, 0x180814496, 0x90a03540, 0x194001630,
    0x6a000f80, 0x8029ec02, 0x2801d302, 0x10019291c, 0x140258a8,
    0x1280984c, 0x420938a1, 0x1c20a4005, 0x1023c002e, 0xccf2800,
    0xf1142040, 0x61240934, 0x3148004e, 0x218881b2, 0x10ff00000,
    0x203078410, 0x205084245, 0x209081431, 0x21050c301, 0x220f01401,
    0x24033040a, 0x280120b88, 0x3010622c0, 0x3fe000000]

private def reach (x : V) := masks.getD x.val 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem masks_ok : ∀ x y : V, (reach x).testBit y.val = true ∨
    (x ≠ y ∧ ∃ w : V, bitGraph 34 base34 x w = true ∧ bitGraph 34 base34 y w = true) := by
  decide +kernel

/-- Pick a target. Soundness only uses the explicit test that it is uncovered. -/
private def target (c : ℕ) : V := ⟨Nat.log2 (0x3ffffffff ^^^ c) % 34, Nat.mod_lt _ (by decide)⟩

private def pool (t : V) :=
  (List.finRange 34).filter fun x => (reach x).testBit t.val

private def reject : ℕ → ℕ → ℕ → Bool
  | 0, c, _ => !(c.testBit (target c).val)
  | n+1, c, b => !(c.testBit (target c).val) &&
      (pool (target c)).all fun x =>
        b.testBit x.val || reject n (c ||| reach x) (b ||| base34.getD x.val 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem checked : reject 6 0 0 = true := by
  decide +kernel

private theorem sound {n c b : ℕ} {I : Finset V} (ok : reject n c b = true)
    (size : I.card ≤ n) (free : ∀ x ∈ I, ∀ y ∈ I, bitGraph 34 base34 x y = false)
    (available : ∀ y ∈ I, b.testBit y.val = false)
    (dom : ∀ t : V, c.testBit t.val = true ∨ ∃ x ∈ I, (reach x).testBit t.val = true) :
    False := by
  induction n generalizing c b I with
  | zero =>
    have miss : c.testBit (target c).val = false := by simpa only [reject,Bool.not_eq_true'] using ok
    obtain ⟨x,i,_⟩ := (dom (target c)).resolve_left (by simp [miss])
    exact (Nat.not_lt_of_ge size) (card_pos.mpr ⟨x,i⟩)
  | succ n ih =>
    rw [reject,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨x,i,a⟩ := (dom (target c)).resolve_left (by simp [ok.1])
    have mem : x ∈ pool (target c) := List.mem_filter.mpr ⟨List.mem_finRange x,a⟩
    have step := List.all_eq_true.mp ok.2 x mem
    rw [available x i,Bool.false_or] at step
    refine ih (I := I.erase x) step (by rw [card_erase_of_mem i]; omega)
      (fun _ j _ k => free _ (mem_erase.mp j).2 _ (mem_erase.mp k).2) ?_ ?_
    · intro y j
      have k := (mem_erase.mp j).2
      rw [Nat.testBit_or,available y k,Bool.false_or]
      exact free x i y k
    intro t
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases dom t with h|⟨y,j,r⟩
    · exact .inl (.inl h)
    by_cases e : y = x
    · subst y
      exact .inl (.inr r)
    exact .inr ⟨y,mem_erase.mpr ⟨e,j⟩,r⟩

private def seven : Finset V := {0,2,9,11,20,23,25}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem witness : seven.card = 7 ∧
    (∀ x ∈ seven, ∀ y ∈ seven, x = y ∨ (reach x).testBit y.val = false) ∧
    (∀ t : V, ∃ x ∈ seven, x = t ∨ bitGraph 34 base34 x t = true) := by
  decide +kernel

def Dominates (A : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ t, ∃ x ∈ S, x = t ∨ A.Adj x t

variable {A : SimpleGraph V} {B : Finset V} {z : V}

private theorem hit (tf : TriangleFreeOn A univ) {p : V ≃ V}
    (sub : ∀ i j, bitGraph 34 base34 i j = true → p j ∈ neighborsIn A univ (p i))
    {x y : V} (e : p x = p y ∨ A.Adj (p x) (p y)) : (reach x).testBit y.val = true := by
  rcases masks_ok x y with m|⟨ne,w,i,j⟩
  · exact m
  rcases e with eq|adj
  · exact (ne (p.injective eq)).elim
  exact (tf (mem_univ _) (mem_univ _) (mem_univ _) adj
    (mem_neighbors.mp (sub x w i)).2 (mem_neighbors.mp (sub y w j)).2).elim

theorem lower (tf : TriangleFreeOn A univ) (copy : Contains34 (neighborsIn A univ))
    (ind : Independent A B) (dom : Dominates A B) : 7 ≤ B.card := by
  obtain ⟨p,sub⟩ := copy
  let I := B.image p.symm
  have back {x} (i : x ∈ I) : p x ∈ B := by
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    rwa [p.apply_symm_apply]
  by_contra! small
  apply sound (I := I) checked
  · unfold I
    rw [card_image_of_injective _ p.symm.injective]
    omega
  · intro x i y j
    exact Bool.eq_false_iff.mpr fun e => ind (back i) (back j) (mem_neighbors.mp (sub x y e)).2
  · intro y _
    exact Nat.zero_testBit _
  intro t
  obtain ⟨y,j,e⟩ := dom (p t)
  refine .inr ⟨p.symm y,mem_image_of_mem _ j,hit tf sub ?_⟩
  rwa [p.apply_symm_apply]

theorem upper (tf : TriangleFreeOn A univ) (copy : Contains34 (neighborsIn A univ)) :
    ∃ S : Finset V, S.card = 7 ∧ Independent A S ∧ Dominates A S := by
  obtain ⟨p,sub⟩ := copy
  refine ⟨seven.image p,(card_image_of_injective _ p.injective).trans witness.1,?_,?_⟩
  · intro a b i j adj
    obtain ⟨x,h,rfl⟩ := mem_image.mp i
    obtain ⟨y,k,rfl⟩ := mem_image.mp j
    have m := (witness.2.1 x h y k).resolve_left (fun e => adj.ne (congrArg p e))
    exact Bool.eq_false_iff.mp m (hit tf sub (.inr adj))
  intro a
  obtain ⟨t,rfl⟩ := p.surjective a
  obtain ⟨x,i,e⟩ := witness.2.2 t
  exact ⟨p x,mem_image_of_mem _ i,e.imp (congrArg p) (fun h => (mem_neighbors.mp (sub x t h)).2)⟩

open Frozen

/-- PairShape already entails domination, including outside the cut. -/
theorem no_copy (p : PairShape A B z) : ¬ Contains34 (neighborsIn A univ) := by
  have dom : Dominates A B := by
    intro t
    by_cases i : t ∈ B
    · exact ⟨t,i,.inl rfl⟩
    by_cases e : A.Adj z t
    · exact ⟨z,p.root,.inr e⟩
    have out : t ∈ others A B z := mem_sdiff.mpr
      ⟨mem_dual.mpr ⟨mem_univ _,fun eq => i (eq.symm ▸ p.root),e⟩,fun m => i (mem_erase.mp m).2⟩
    have pos : 0 < (neighborsIn A B t).card := by
      by_cases one : (neighborsIn A B t).card = 1
      · omega
      rw [p.two t (mem_filter.mpr ⟨out,one⟩)]
      decide
    obtain ⟨x,m⟩ := card_pos.mp pos
    exact ⟨x,(mem_neighbors.mp m).1,.inr (mem_neighbors.mp m).2.symm⟩
  intro copy
  have := lower p.thin.tf copy p.ind dom
  have := p.five
  omega

/-- Applying a census to the standalone short test requires a separate
test above its upper endpoint. The original test has no ambient ceiling. -/
theorem lift_floor {k : ℕ}
    (count : ∀ {X : V → Finset V}, ResidualGraph 118 k X → Contains34 X)
    (tail : PocketContactTest (2*(k+1))) : PocketContactTest 258 := by
  intro A B z p total
  refine tail p ?_
  by_contra! small
  obtain ⟨_,even⟩ := mass_even A univ
  apply no_copy p
  apply count
  refine ⟨fun x i => (mem_neighbors.mp i).2.ne rfl,?_,?_,?_,?_⟩
  · intro x y i
    have a := (mem_neighbors.mp i).2
    refine ⟨mem_neighbors.mpr ⟨mem_univ _,a.symm⟩,disjoint_left.mpr ?_⟩
    intro w j l
    exact p.thin.tf (mem_univ x) (mem_univ y) (mem_univ w) a
      (mem_neighbors.mp j).2 (mem_neighbors.mp l).2
  · change 2*118 ≤ mass A univ
    omega
  · change mass A univ ≤ 2*k
    omega
  intro I h
  exact p.thin.cap I (subset_univ _) (fun _ _ i j e =>
    disjoint_left.mp (h _ i) j (mem_neighbors.mpr ⟨mem_univ _,e⟩))

theorem of_copy67 (first : MarkSums.Copy67) (tail : PocketContactTest 260) :
    PocketContactTest 258 := by
  refine lift_floor (k := 129) ?_ tail
  intro X r
  by_contra out
  exact (show ¬ (260 ≤ 2*129) by decide) ((first.lower r out).trans r.upper)

theorem of_census (c : Census34) (tail : PocketContactTest 262) :
    PocketContactTest 258 :=
  lift_floor (k := 130) (fun {_} r => c.contains r) tail

end Contact100
end Erdos151
