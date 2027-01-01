import MathProofs.HasseJump.BagAtomRows

/-! # The largest inseparable set of retained vertices

The unrestricted bound on a list of names matters when composing
list machines. Their local cost premises range over all arguments.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset

variable (P : Poset) (L : ℕ)

theorem retained_bound {B : Finset (Fin P.code.N)} (area : Together P B)
    (keep : ∀ x ∈ B, ¬ Pairs.Leaf P L x) : B.card ≤ largest P L := by
  obtain ⟨s,ms,ok⟩ := seed P B area
  have sub : B ⊆ core P L s := fun x m => (mem_core P L s x).mpr ⟨ok x m,keep x m⟩
  have cap := le_largest P L s ms
  rw [members_length] at cap
  exact (card_le_card sub).trans cap

theorem size_iff (n : ℕ) :
    largest P L ≤ n ↔ ∀ B, Together P B → (∀ x ∈ B, ¬ Pairs.Leaf P L x) → B.card ≤ n := by
  refine ⟨fun le B t h => (retained_bound P L t h).trans le,fun h => ?_⟩
  obtain ⟨s,_,eq⟩ := attaining P L
  rw [← eq,members_length]
  exact h _ (together_core P L s) (fun x m => ((mem_core P L s x).mp m).2)

theorem any_length (s : List ℕ) : (members P L s).length ≤ largest P L := by
  rw [members_length]
  exact retained_bound P L (together_core P L s) (fun x m => ((mem_core P L s x).mp m).2)

theorem le_pairs : largest P L ≤ Pairs.largest P L := by
  refine (size_iff P L _).mpr fun B area keep => ?_
  rcases B.eq_empty_or_nonempty with rfl | ne
  · exact Nat.zero_le _
  obtain ⟨a,ma⟩ := ne
  let g := Blocks.label P a.val
  have empty : [] ∈ cuts P :=
    List.mem_filter.mpr ⟨Slices.rows_mem _ _ _ (by simp) (by simp),rfl⟩
  have eq : Slices.step P [] = Blocks.step P := by
    funext i j
    simp [Slices.step,Blocks.step]
  have sub : B ⊆ Pairs.core P L g := by
    intro x mx
    refine (Pairs.mem_core P L g x).mpr ⟨(Blocks.mem_group P g x).mpr ?_,keep x mx⟩
    have same := area [] empty x mx (by simp) a ma (by simp)
    unfold Slices.label Slices.reached at same
    rw [eq] at same
    exact same
  have cap := Pairs.le_largest P L g
  rw [Pairs.members_length] at cap
  exact (card_le_card sub).trans cap

theorem mono (K : ℕ) (le : L ≤ K) : largest P L ≤ largest P K := by
  refine (size_iff P L _).mpr fun B area keep => retained_bound P K area ?_
  intro x m leaf
  refine keep x m ((Pairs.leaf_iff P L x).mpr fun y z xy xz => ?_)
  exact le.trans_lt ((Pairs.leaf_iff P K x).mp leaf y z xy xz)

variable {P L} {r : Fin P.code.N → Fin P.code.N → Bool} [DecidableRel (HasseAdj P.code.rel)]

def Local (P : Poset) [DecidableRel (HasseAdj P.code.rel)]
    (r : Fin P.code.N → Fin P.code.N → Bool) (B : Finset (Fin P.code.N)) : Prop :=
  Together P B ∧ (B = ∅ ∨ ∃ p, B ⊆ bag (HasseAdj P.code.rel) r p)

theorem Local.alphabet {B : Finset (Fin P.code.N)} (loc : Local P r B)
    (bottom : ∀ x y, r x y → Pairs.Leaf P L y → x = y) :
    ∃ s ∈ Slices.rows P.code.N 3, ∃ a ≤ P.code.N,
      ∀ x ∈ B, x.val = a ∨ x ∈ core P L s := by
  obtain ⟨s,ms,ok⟩ := seed P B loc.1
  rcases loc.2 with eq | ⟨p,sub⟩
  · exact ⟨s,ms,0,Nat.zero_le _,by simp [eq]⟩
  refine ⟨s,ms,p.val,p.isLt.le,fun x mx => ?_⟩
  by_cases leaf : Pairs.Leaf P L x
  · exact .inl (congrArg Fin.val (bottom p x ((Frontier.mem _ _ _ _).mp (sub mx)).1 leaf).symm)
  exact .inr ((mem_core P L s x).mpr ⟨ok x mx,leaf⟩)

theorem Local.bound {B : Finset (Fin P.code.N)} (loc : Local P r B)
    (bottom : ∀ x y, r x y → Pairs.Leaf P L y → x = y) :
    B.card ≤ largest P L + 1 := by
  rcases loc.2 with eq | ⟨p,sub⟩
  · simp [eq]
  have cap : (B.erase p).card ≤ largest P L := by
    refine retained_bound P L (loc.1.subset (fun _ q => mem_of_mem_erase q)) ?_
    intro x m leaf
    exact (mem_erase.mp m).1 (bottom p x
      ((Frontier.mem _ _ _ _).mp (sub (mem_of_mem_erase m))).1 leaf).symm
  by_cases m : p ∈ B
  · exact (card_erase_add_one m).ge.trans (Nat.succ_le_succ cap)
  rw [erase_eq_of_notMem m] at cap
  exact cap.trans (Nat.le_succ _)

end HasseJump.Frontier.Exact.Atoms
