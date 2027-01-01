import MathProofs.HasseJump.BagCoverage

/-! # A rooted decomposition on the positions of a binary bag tree -/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop}
  {T : BagTree V} {t : ℕ}

/-- All the conditions can be read from positions and their bags. -/
structure Valid (G : V → V → Prop) (T : BagTree V) (t : ℕ) : Prop where
  full : CoversRegion G T univ
  small : ∀ p, (T.look p).length ≤ t+1

/-- Turn the prefix order into parent pointers. The bag at each position
is exactly the list at that position, regarded as a set. -/
theorem Valid.treewidth (h : Valid G T t) : TreewidthLE G t := by
  let I := ↥T.paths
  obtain ⟨F,anc⟩ := forest_of_order (G := fun _ _ : I => False) (d := Fintype.card I)
    (fun i j => j.val <+: i.val) (fun _ => List.prefix_refl _)
    (fun a b => b.trans a)
    (fun a b => Subtype.ext (b.eq_of_length (le_antisymm b.length_le a.length_le)))
    (fun a b => List.prefix_or_prefix_of_prefix b a)
    (fun _ _ e => e.elim) (fun _ s _ => card_le_univ s)
  choose top ht using fun x => h.full.home x (mem_univ x)
  let home : V → I := fun x => ⟨top x,path_of_mem (ht x).here⟩
  let bag : I → Finset V := fun i => (T.look i.val).toFinset
  have mem (i : I) (x : V) : x ∈ bag i ↔ x ∈ T.look i.val := List.mem_toFinset
  refine ⟨⟨I,inferInstance,Fintype.card I,F,bag,?_,home,?_,?_,?_,?_⟩⟩
  · intro i
    unfold bag
    rw [List.toFinset_card_of_nodup (h.full.distinct i.val)]
    exact h.small i.val
  · exact fun x => (mem _ _).mpr (ht x).here
  · exact fun i x hx => (anc i (home x)).mpr ((ht x).above i.val ((mem i x).mp hx))
  · intro i j x hx ij jx
    exact (mem j x).mpr ((ht x).between i.val ((mem i x).mp hx) j.val
      ((anc j (home x)).mp jx) ((anc i j).mp ij))
  · intro x y e
    obtain ⟨p,hx,hy⟩ := h.full.edge x (mem_univ x) y (mem_univ y) e
    let i : I := ⟨p,path_of_mem hx⟩
    exact ⟨i,(mem i x).mpr hx,(mem i y).mpr hy⟩

-- A directed cover in either direction uses the very same position.
omit [DecidableEq V] in
theorem CoversRegion.symmetrize (h : CoversRegion G T univ) :
    CoversRegion (fun x y => G x y ∨ G y x) T univ := by
  refine ⟨h.distinct,h.inside,h.home,?_⟩
  rintro x hx y hy (e|e)
  · exact h.edge x hx y hy e
  · obtain ⟨p,a,b⟩ := h.edge y hy x hx e
    exact ⟨p,b,a⟩

end HasseJump.Frontier.BagTree
