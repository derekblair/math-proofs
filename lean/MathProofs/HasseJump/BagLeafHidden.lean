import MathProofs.HasseJump.BagLeafRepeat

/-! # An unrestricted table for branches hanging off a leaf target

Use the whole vertex set of the leaf throughout, including the hidden names.
All width-bounded tips are seeds. Close under joining two earlier rows at
any small bag. A round builds witnesses, and all rounds together still use
the same ternary universe. Neither an elimination order nor a proposed
partition into hidden components is required.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide GuideTree

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U B : Area n}
  {g l r : GuideTree n} {v : Row n} {L : Rows n}

def Small (k : ℕ) (g : GuideTree n) : Prop :=
  ∀ W ∈ g.bags, W.card ≤ k+1

theorem small_tip : Small k (.tip B) ↔ B.card ≤ k+1 := by
  simp [Small, bags]

theorem small_fork :
    Small k (.fork B l r) ↔ B.card ≤ k+1 ∧ Small k l ∧ Small k r := by
  simp only [Small, bags, Finset.forall_mem_insert, Finset.forall_mem_union]

theorem Valid.tip (h : B ⊆ U) : Valid G U (.tip B) := by
  refine ⟨h,trivial,?_⟩
  intro x hx
  exact ((mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1).elim

theorem combine_iff (sym : ∀ x y, G x y = G y x) (sub : B ⊆ U)
    (hl : Valid G U l) (hr : Valid G U r) :
    v ∈ combine G U B (row l) (row r) ↔
      Valid G U (.fork B l r) ∧ v = row (.fork B l r) := by
  rw [valid_fork sym, combine]
  split
  · rename_i h
    exact ⟨fun m => ⟨⟨sub,hl,hr,h⟩,mem_singleton.mp m⟩,
      fun h => mem_singleton.mpr h.2⟩
  rename_i h
  exact ⟨fun m => (notMem_empty _ m).elim,fun m => (h m.1.2.2.2).elim⟩

theorem Valid.children (sym : ∀ x y, G x y = G y x) (h : Valid G U (.fork B l r)) :
    Valid G U l ∧ Valid G U r ∧
      row (.fork B l r) ∈ combine G U B (row l) (row r) := by
  obtain ⟨sub,hl,hr,_⟩ := (valid_fork sym).mp h
  exact ⟨hl,hr,(combine_iff sym sub hl hr).mpr ⟨h,rfl⟩⟩

/-- The bound also applies when rows come from unrelated tree shapes. -/
theorem valid_card (h : ∀ v ∈ L, ∃ g, Valid G U g ∧ v = row g) : L.card ≤ 3^U.card := by
  rw [← card_colours]
  let f := fun v : Row n => (v.1, v.1 ∪ v.2)
  refine (card_le_card (show L ⊆ (colours U).image f from ?_)).trans card_image_le
  intro v hv
  obtain ⟨g,valid,rfl⟩ := h v hv
  exact mem_image.mpr ⟨(g.bag,g.names \ g.bag),mem_colours.mpr
    ⟨g.bag_subset_names.trans valid.1,fun _ p => mem_sdiff.mpr
      ⟨valid.1 (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩⟩,
    Prod.ext rfl (union_sdiff_of_subset g.bag_subset_names)⟩

def freeBags (U : Area n) (k : ℕ) := U.powerset.filter fun W => W.card ≤ k+1

def seeds (U : Area n) (k : ℕ) : Rows n :=
  (freeBags U k).image fun W => (W,W)

def grow (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (L : Rows n) : Rows n :=
  (freeBags U k).biUnion fun W => L.biUnion fun a => L.biUnion (combine G U W a)

def hidden (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : Rows n :=
  rounds (grow G U k) (seeds U k) (3^U.card)

theorem grow_sound (sym : ∀ x y, G x y = G y x) (j : ℕ)
    (m : v ∈ rounds (grow G U k) (seeds U k) j) :
    ∃ g, Small k g ∧ Valid G U g ∧ v = row g := by
  induction j generalizing v with
  | zero =>
    obtain ⟨B,h,rfl⟩ := mem_image.mp (show v ∈ seeds U k from m)
    obtain ⟨sub,bound⟩ := mem_filter.mp h
    exact ⟨.tip B,small_tip.mpr bound,Valid.tip (mem_powerset.mp sub),rfl⟩
  | succ j ih =>
    rcases mem_union.mp m with prev | add
    · exact ih prev
    simp only [grow,mem_biUnion,freeBags,mem_filter,mem_powerset] at add
    obtain ⟨B,⟨sub,bound⟩,a,ha,b,hb,c⟩ := add
    obtain ⟨l,sl,hl,rfl⟩ := ih ha
    obtain ⟨r,sr,hr,rfl⟩ := ih hb
    exact ⟨.fork B l r,small_fork.mpr ⟨bound,sl,sr⟩,(combine_iff sym sub hl hr).mp c⟩

theorem grow_card (sym : ∀ x y, G x y = G y x) (j : ℕ) :
    (rounds (grow G U k) (seeds U k) j).card ≤ 3^U.card := by
  apply valid_card (G := G)
  intro v m
  obtain ⟨g,_,h⟩ := grow_sound sym j m
  exact ⟨g,h⟩

theorem hidden_complete (sym : ∀ x y, G x y = G y x) (s : Small k g) (h : Valid G U g) :
    row g ∈ hidden G U k := by
  induction g with
  | tip B =>
    apply rounds_start
    exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr h.1,small_tip.mp s⟩,rfl⟩
  | fork B l r il ir =>
    obtain ⟨w,sl,sr⟩ := small_fork.mp s
    obtain ⟨hl,hr,c⟩ := h.children sym
    apply rounds_closed (grow_card (U := U) (k := k) sym (3^U.card+1))
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr
      ((fork B l r).bag_subset_names.trans h.1),w⟩,
      mem_biUnion.mpr ⟨_,il sl hl,mem_biUnion.mpr ⟨_,ir sr hr,c⟩⟩⟩

theorem mem_hidden (sym : ∀ x y, G x y = G y x) :
    v ∈ hidden G U k ↔ ∃ g, Small k g ∧ Valid G U g ∧ v = row g := by
  refine ⟨grow_sound sym _,?_⟩
  rintro ⟨g,s,h,rfl⟩
  exact hidden_complete sym s h

end HasseJump.Frontier.Detour.Leaf
