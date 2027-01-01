import MathProofs.HasseJump.BagLeafHidden

/-! # Attaching arbitrary hidden branches at a retained position

The new fork duplicates the old root bag. This permits attachments even
at terminal positions without creating another retained load entry.
Every boundary name in the hidden branch must already be present at the
attachment. The common edge and connectivity tests use the full graph.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A : Area n}
  {g h : GuideTree n} {v : Row n} {L R : Rows n}

def hang (G : Fin n → Fin n → Bool) (U A : Area n) (H L : Rows n) : Rows n :=
  L.biUnion fun a => (H.filter fun b => b.2 ∩ A ⊆ a.1).biUnion (combine G U a.1 a)

def mount (G : Fin n → Fin n → Bool) (U A : Area n) (H L : Rows n) : Rows n :=
  rounds (hang G U A H) L (3^U.card)

def HasTrees (G : Fin n → Fin n → Bool) (U : Area n) (P : GuideTree n → Prop) (L : Rows n) :=
  ∀ v ∈ L, ∃ g, P g ∧ Valid G U g ∧ v = row g

variable {P : GuideTree n → Prop}

theorem HasTrees.card (a : HasTrees G U P L) : L.card ≤ 3^U.card := by
  apply valid_card (G := G)
  intro v hv
  obtain ⟨g,_,h⟩ := a v hv
  exact ⟨g,h⟩

theorem HasTrees.hang (sym : ∀ x y, G x y = G y x) (a : HasTrees G U P L)
    (keep : ∀ g h, P g → Small k h → h.names ∩ A ⊆ g.bag →
      P (.fork g.bag g h)) (j : ℕ) :
    HasTrees G U P (rounds (Leaf.hang G U A (hidden G U k)) L j) := by
  induction j with
  | zero => exact a
  | succ j ih =>
    intro v hv
    rcases mem_union.mp hv with old | new
    · exact ih v old
    simp only [Leaf.hang,mem_biUnion,mem_filter] at new
    obtain ⟨x,hx,y,⟨hy,ok⟩,pair⟩ := new
    obtain ⟨g,p,hg,rfl⟩ := ih x hx
    obtain ⟨h,s,hh,rfl⟩ := (mem_hidden sym).mp hy
    exact ⟨_,keep g h p s ok,(combine_iff sym (g.bag_subset_names.trans hg.1) hg hh).mp pair⟩

theorem mount_start (H : Rows n) : L ⊆ mount G U A H L :=
  rounds_start _ _ _

theorem mount_add (sym : ∀ x y, G x y = G y x) (a : HasTrees G U P L)
    (m : row g ∈ mount G U A (hidden G U k) L)
    (s : Small k h) (mask : h.names ∩ A ⊆ g.bag)
    (ok : Valid G U (.fork g.bag g h)) :
    row (.fork g.bag g h) ∈ mount G U A (hidden G U k) L := by
  have anyTree : HasTrees G U (fun _ => True) L := by
    intro v hv
    obtain ⟨t,_,ht⟩ := a v hv
    exact ⟨t,trivial,ht⟩
  have bound := (anyTree.hang (k := k) (A := A) sym
    (fun _ _ _ _ _ => trivial) (3^U.card+1)).card
  obtain ⟨_,hh,c⟩ := ok.children sym
  apply rounds_closed bound
  exact mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨row h,
    mem_filter.mpr ⟨hidden_complete sym s hh,mask⟩,c⟩⟩

theorem mount_mono {H : Rows n} (hl : L ⊆ R) : mount G U A H L ⊆ mount G U A H R := by
  unfold mount
  generalize 3^U.card = j
  induction j with
  | zero => exact hl
  | succ j ih =>
    apply union_subset_union ih
    intro v hv
    obtain ⟨x,hx,hit⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨x,ih hx,hit⟩

end HasseJump.Frontier.Detour.Leaf
