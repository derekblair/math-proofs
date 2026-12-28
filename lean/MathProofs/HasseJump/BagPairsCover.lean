import MathProofs.HasseJump.BagPairsGuardCost

/-! # Comparing the reduced alphabet to local vertex covers

Every retained vertex outside a given cover witnesses a pair of
cover vertices with at most L common neighbors. Conversely, at a
feasible cutoff, the retained vertices themselves form a cover.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset

variable (P : Poset)

def CoversGroup (g : ℕ) (C : Finset (Fin P.code.N)) : Prop :=
  ∀ x ∈ Blocks.group P g, ∀ y, HasseAdj P.code.rel x y → x ∈ C ∨ y ∈ C

def LocalCovers (q : ℕ) : Prop :=
  ∀ g, ∃ C, CoversGroup P g C ∧ C.card ≤ q

noncomputable def coverNumber := sInf {q | LocalCovers P q}

theorem cover_spec : LocalCovers P (coverNumber P) := by
  refine csInf_mem (s := {q | LocalCovers P q}) ⟨P.code.N,fun _ => ⟨univ,?_,?_⟩⟩
  · exact fun x _ _ _ => .inl (mem_univ x)
  · simp

theorem cover_le {q : ℕ} (h : LocalCovers P q) : coverNumber P ≤ q :=
  Nat.sInf_le (s := {q | LocalCovers P q}) h

theorem core_bound (L g : ℕ) {C : Finset (Fin P.code.N)} (h : CoversGroup P g C) :
    (core P L g).card ≤ C.card + C.card*C.card*L := by
  let small := fun p : Fin P.code.N × Fin P.code.N =>
    if (common P p.1 p.2).card ≤ L then common P p.1 p.2 else ∅
  have sub : core P L g ⊆ C ∪ (C ×ˢ C).biUnion small := by
    intro x hx
    obtain ⟨mg,keep⟩ := (mem_core P L g x).mp hx
    by_cases inC : x ∈ C
    · exact mem_union_left _ inC
    apply mem_union_right
    by_contra out
    refine keep ((leaf_iff P L x).mpr ?_)
    intro y z xy xz
    by_contra! few
    have mem : (y,z) ∈ C ×ˢ C := mem_product.mpr
      ⟨(h x mg y xy).resolve_left inC,(h x mg z xz).resolve_left inC⟩
    refine out (mem_biUnion.mpr ⟨(y,z),mem,?_⟩)
    change x ∈ (if (common P y z).card ≤ L then common P y z else ∅)
    rw [if_pos few]
    exact (mem_common P x y z).mpr ⟨Or.symm xy,Or.symm xz⟩
  have cap : ∀ p ∈ C ×ˢ C, (small p).card ≤ L := by
    intro p _
    unfold small
    split
    · assumption
    · simp
  have total := card_biUnion_le_card_mul _ _ _ cap
  rw [card_product] at total
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left total _))

theorem largest_bound (L : ℕ) :
    largest P L ≤ coverNumber P + coverNumber P * coverNumber P * L := by
  apply largest_le
  intro i
  obtain ⟨C,h,cap⟩ := cover_spec P i
  exact (core_bound P L i h).trans
    (Nat.add_le_add cap (Nat.mul_le_mul_right L (Nat.mul_le_mul cap cap)))

theorem cover_le_largest (L : ℕ) (ok : treewidth (HasseAdj P.code.rel) ≤ L) :
    coverNumber P ≤ largest P L := by
  classical
  obtain ⟨D⟩ := treewidth_attained (HasseAdj P.code.rel)
  obtain ⟨r,h⟩ := Frontier.complete _ _ D
  refine cover_le P fun g => ⟨core P L g,?_,by rw [← members_length]; exact le_largest P L g⟩
  intro x hx y xy
  by_cases leaf : Leaf P L x
  · have m : y ∈ Blocks.group P g := by
      rw [Blocks.mem_group,← Blocks.label_edge P xy]
      exact (Blocks.mem_group P g x).mp hx
    exact .inr ((mem_core P L g y).mpr ⟨m,independent h ok leaf xy⟩)
  exact .inl ((mem_core P L g x).mpr ⟨hx,leaf⟩)

theorem width_le_cover : treewidth (HasseAdj P.code.rel) ≤ coverNumber P := by
  classical
  choose C hc size using cover_spec P
  let label := fun x : Fin P.code.N => Blocks.label P x.val
  let picked := fun x => x ∈ C (label x)
  let r := fun x y : Fin P.code.N => decide (x = y ∨
    label x = label y ∧ picked y ∧ (picked x → y ≤ x))
  have iffR (x y) : r x y ↔ x = y ∨ label x = label y ∧ picked y ∧ (picked x → y ≤ x) := by
    simp only [r,decide_eq_true_eq]
  have valid : Frontier.Valid (HasseAdj P.code.rel) r (coverNumber P) := by
    refine ⟨fun x => (iffR x x).mpr (.inl rfl),?_,?_,?_,?_,?_⟩
    · intro x y z xy yz
      rcases (iffR x y).mp xy with rfl | ⟨a,py,u⟩
      · exact yz
      rcases (iffR y z).mp yz with rfl | ⟨b,pz,v⟩
      · exact xy
      exact (iffR x z).mpr (.inr ⟨a.trans b,pz,fun px => (v py).trans (u px)⟩)
    · intro x y xy yx
      rcases (iffR x y).mp xy with eq | ⟨_,py,u⟩
      · exact eq
      rcases (iffR y x).mp yx with eq | ⟨_,px,v⟩
      · exact eq.symm
      exact le_antisymm (v py) (u px)
    · intro x y z xy xz
      rcases (iffR x y).mp xy with rfl | ⟨a,py,_⟩
      · exact .inl xz
      rcases (iffR x z).mp xz with rfl | ⟨b,pz,_⟩
      · exact .inr xy
      rcases le_total z y with zy | yz
      · exact .inl ((iffR y z).mpr (.inr ⟨a.symm.trans b,pz,fun _ => zy⟩))
      exact .inr ((iffR z y).mpr (.inr ⟨b.symm.trans a,py,fun _ => yz⟩))
    · intro x y e
      have same : label x = label y := Blocks.label_edge P e
      have hit : picked x ∨ picked y := by
        have w := hc (label x) x ((Blocks.mem_group _ _ _).mpr rfl) y e
        exact w.imp_right fun m => show y ∈ C (label y) from same ▸ m
      by_cases a : picked x
      · by_cases b : picked y
        · rcases le_total y x with yx | xy
          · exact .inl ((iffR x y).mpr (.inr ⟨same,b,fun _ => yx⟩))
          exact .inr ((iffR y x).mpr (.inr ⟨same.symm,a,fun _ => xy⟩))
        exact .inr ((iffR y x).mpr (.inr ⟨same.symm,a,fun m => (b m).elim⟩))
      exact .inl ((iffR x y).mpr (.inr ⟨same,hit.resolve_left a,fun m => (a m).elim⟩))
    · intro x
      refine (card_le_card ?_).trans ((card_insert_le x (C (label x))).trans
        (Nat.succ_le_succ (size (label x))))
      intro y hy
      rcases (iffR x y).mp ((Frontier.mem _ _ _ _).mp hy).1 with rfl | ⟨a,py,_⟩
      · exact mem_insert_self _ _
      rw [a]
      exact mem_insert_of_mem py
  obtain ⟨D,_⟩ := Frontier.sound _ _ _ valid
  exact Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) ⟨D⟩

end HasseJump.Frontier.Exact.Pairs
