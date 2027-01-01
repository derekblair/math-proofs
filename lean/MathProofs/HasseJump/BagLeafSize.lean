import MathProofs.HasseJump.BagLeafBranches

/-! # Bounding the unfolded unrestricted witness

Both children may refer to the same table. What pays for their
unfolding is that each name absent at a child root is charged to at
most one child, and it stays absent at the new root. A newly produced
row has at least one such name below its own bag.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k j : ℕ} {G : Fin n → Fin n → Bool} {U B : Area n}
  {l r : GuideTree n} {v : Row n}

def forks : GuideTree n → ℕ
  | .tip _ => 0
  | .fork _ a b => forks a + forks b + 1

def charge (v : Row n) := (v.2 \ v.1).card

theorem fork_charge (h : (GuideTree.fork B l r).Linked) :
    charge (row l) + charge (row r) ≤ charge (row (.fork B l r)) := by
  obtain ⟨_,_,a,b,together⟩ := h
  have left : l.names \ l.bag ⊆ l.names \ B := by
    intro x m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨i,fun k => j (a (mem_inter.mpr ⟨k,i⟩))⟩
  have right : r.names \ r.bag ⊆ r.names \ B := by
    intro x m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨i,fun k => j (b (mem_inter.mpr ⟨k,i⟩))⟩
  have apart : Disjoint (l.names \ B) (r.names \ B) := by
    refine disjoint_left.mpr fun x i j => ?_
    exact (mem_sdiff.mp i).2 (together (mem_inter.mpr ⟨(mem_sdiff.mp i).1,(mem_sdiff.mp j).1⟩))
  apply (Nat.add_le_add (card_le_card left) (card_le_card right)).trans
  rw [← card_union_of_disjoint apart,← union_sdiff_distrib]
  exact card_le_card (sdiff_subset_sdiff (show l.names ∪ r.names ⊆ B ∪ (l.names ∪ r.names) from subset_union_right) subset_rfl)

theorem fresh_charge (good : Branch G U k v l) (new : v ∉ seeds U k) : 0 < charge v := by
  obtain ⟨sm,val,rfl⟩ := good
  by_contra! h
  have eq : l.names = l.bag :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero h)))
      l.bag_subset_names
  have m : l.bag ∈ freeBags U k := mem_filter.mpr ⟨mem_powerset.mpr
    (l.bag_subset_names.trans val.1),sm l.bag (by cases l <;> simp [GuideTree.bag,GuideTree.bags])⟩
  exact new (mem_image.mpr ⟨_,m,Prod.ext rfl eq.symm⟩)

theorem branch_cost (sym : ∀ x y, G x y = G y x)
    (m : v ∈ rounds (grow G U k) (seeds U k) j) :
    forks ((Book.run (branchStep G U k) (branchStart U k) j).read v) ≤ j * charge v := by
  induction j generalizing v with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    let T := Book.run (branchStep G U k) (branchStart U k) j
    have t : T.Records (rounds (grow G U k) (seeds U k) j) (Branch G U k) :=
      Book.Records.run branch_start (fun h => branch_step sym h) _
    change forks ((T.keep (branchStep G U k T)).read v) ≤ _
    simp only [Book.keep,t.1]
    split
    · rename_i old
      exact (ih old).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rename_i miss
    have add := (mem_union.mp m).resolve_left miss
    have new := (branch_step sym t).2 v add
    have pos := fresh_charge new (fun h => miss (rounds_start _ _ _ h))
    have read : ∃ x ∈ T.keys, ∃ y ∈ T.keys,
        (branchStep G U k T).read v = .fork v.1 (T.read x) (T.read y) := by
      simp only [grow,mem_biUnion,← t.1] at add
      obtain ⟨B,_,a,ha,b,hb,c⟩ := add
      obtain ⟨x,hx,y,hy,_,_,eq⟩ := Book.back_spec (make := GuideTree.fork)
        (ok := fun _ _ _ => true) ha hb rfl c
      rw [← Book.combine_bag c] at eq
      exact ⟨x,hx,y,hy,eq⟩
    obtain ⟨x,hx,y,hy,eq⟩ := read
    rw [eq] at new ⊢
    rw [t.1] at hx hy
    have sum : charge x + charge y ≤ charge v := by
      have f := fork_charge new.2.1.2.1
      rwa [← (t.2 x hx).2.2,← (t.2 y hy).2.2,← new.2.2] at f
    rw [forks,Nat.succ_mul]
    apply Nat.add_le_add _ pos
    apply (Nat.add_le_add (ih hx) (ih hy)).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ sum

theorem branches_cost (sym : ∀ x y, G x y = G y x) (m : v ∈ hidden G U k) :
    forks ((branches G U k).read v) ≤ 3^U.card * U.card := by
  refine (branch_cost sym m).trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨_,_,valid,rfl⟩ := (mem_hidden sym).mp m
  exact card_le_card (sdiff_subset.trans valid.1)

end HasseJump.Frontier.Detour.Leaf
