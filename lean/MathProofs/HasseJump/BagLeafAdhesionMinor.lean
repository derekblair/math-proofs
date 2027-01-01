import MathProofs.HasseJump.BagLeafAdhesionContract
import MathProofs.HasseJump.BagLeafAdhesionComplete
import MathProofs.HasseJump.BagSelectGrowth

/-! # Certificate of exact recovery for nonclique adhesions

A separate contraction can be used at each original guide bag. Its
fibres must be connected and every edge required locally must lift to
an original edge. There is no requirement that all added edges lift
under one global contraction. The finite test checks supplied maps.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G H : Fin n → Fin n → Bool} {U : Area n} {d : GuideTree n}
  {f : Fin n → Fin n} {maps : Area n → Fin n → Fin n}

def MinorMap (G H : Fin n → Fin n → Bool) (U : Area n) (f : Fin n → Fin n) : Prop :=
  ConnectedFibres G f ∧ ∀ x ∈ U, ∀ y ∈ U, H x y = true →
    ∃ a b, f a = x ∧ f b = y ∧ G a b = true

theorem MinorMap.width (m : MinorMap G H U f) (sym : ∀ x y, G x y = G y x)
    (w : TreewidthLE (fun x y => G x y = true) k) :
    TreewidthLE (fun x y => induced H U x y = true) k := by
  obtain ⟨g,l,all,c,s⟩ := Select.Fatness.from_treewidth (G := G) (fun _ _ e => e) w
  have edges : g.Inside G ∅ :=
    fun a ha b e => c a (mem_sdiff.mp ha).1 b (by rw [all]; exact mem_univ _) e
  have link := collapseBags_linked sym m.1 l (P := ∅) (by simp) edges
  obtain ⟨t,lt,names,small,sub⟩ := restore_isolates link (collapseBags_small f s) univ
  rw [union_eq_right.mpr (subset_univ _)] at names
  have cov : t.Covers (induced H U) := by
    intro x _ y _ e
    obtain ⟨i,j,h⟩ := induced_iff.mp e
    obtain ⟨a,b,fa,fb,ab⟩ := m.2 x i y j h
    obtain ⟨B,p,u,v⟩ := c a (all.symm ▸ mem_univ a) b (all.symm ▸ mem_univ b) ab
    refine ⟨B.image f,sub ?_,mem_image.mpr ⟨a,u,fa⟩,mem_image.mpr ⟨b,v,fb⟩⟩
    rw [collapseBags_bags]
    exact mem_image.mpr ⟨B,p,rfl⟩
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => induced H U x y = true)
    (fun _ _ e => e) lt names cov small
  exact ⟨T⟩

def LocalMinors (G : Fin n → Fin n → Bool) (d : GuideTree n) : Prop :=
  ∀ U ∈ d.bags, ∃ f, MinorMap G (fillAdhesions G d) U f

theorem LocalMinors.width (m : LocalMinors G d) (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    TreewidthLE (fun x y => fillAdhesions G d x y = true) k ↔
      TreewidthLE (fun x y => G x y = true) k := by
  refine ⟨Exact.Completion.restrictWidth (fun _ _ e => fillAdhesions_iff.mpr (.inl e)),?_⟩
  intro w
  apply (fillAdhesions_width link all edges).mpr
  intro B h
  obtain ⟨_,model⟩ := m B h
  exact model.width sym w

theorem stitchGuide_minors (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) (m : LocalMinors G d) :
    (∃ g, stitchGuide G k d = some g) ↔ TreewidthLE (fun x y => G x y = true) k :=
  (stitchGuide_iff sym link all edges).trans (m.width sym link all edges)

private theorem along_fibre {a b : Fin n} {P : Fin n → Prop}
    (closed : ∀ x ∈ U, ∀ y ∈ U, P x → G x y = true ∨ G y x = true → P y)
    (ma : a ∈ U) (mb : b ∈ U) (pa : P a) (h : Link G U a b) : P b := by
  obtain ⟨l,route,inside⟩ := h
  induction route with
  | edge e => exact closed _ ma _ mb pa (.inl e)
  | step e _ ih =>
    obtain ⟨mz,tail⟩ := List.forall_mem_cons.mp inside
    exact ih mz (closed _ ma _ mz pa (.inl e)) tail

def connectedBit (G : Fin n → Fin n → Bool) (U : Area n) : Bool :=
  decide (∀ a ∈ U, U ⊆ Select.liveSide G U a)

theorem connectedBit_iff (sym : ∀ x y, G x y = G y x) :
    connectedBit G U = true ↔ ConnectedSet (fun a b => G a b = true) U := by
  rw [connectedBit,decide_eq_true_eq]
  constructor
  · intro test P start closed b mb
    obtain ⟨a,ma,pa⟩ := start
    rcases ((Select.mem_liveSide ma).mp (test a ma mb)).2 with eq | e
    · exact eq.symm ▸ pa
    exact along_fibre closed ma mb pa e
  intro con a ma b mb
  refine (Select.mem_liveSide ma).mpr ⟨mb,?_⟩
  rw [eq_comm]
  refine con (fun x => a = x ∨ Link G U a x) ⟨a,ma,.inl rfl⟩ ?_ b mb
  intro x mx y _ hx e
  have hit : G x y = true := e.elim id (fun h => (sym x y).trans h)
  right
  rcases hx with rfl | path
  · exact Link.edge hit
  exact path.trans (Link.edge hit) mx

def checkMinor (G H : Fin n → Fin n → Bool) (U : Area n) (f : Fin n → Fin n) : Bool :=
  decide ((∀ y ∈ (univ : Area n), connectedBit G (univ.filter fun x => f x = y) = true) ∧
    ∀ x ∈ U, ∀ y ∈ U, H x y = true → ∃ a ∈ (univ : Area n), ∃ b ∈ (univ : Area n), f a = x ∧ f b = y ∧ G a b = true)

theorem checkMinor_iff (sym : ∀ x y, G x y = G y x) :
    checkMinor G H U f = true ↔ MinorMap G H U f := by
  simp only [checkMinor,decide_eq_true_eq,connectedBit_iff sym,MinorMap,ConnectedFibres,mem_univ,true_and,true_implies]

def checkMinors (G : Fin n → Fin n → Bool) (d : GuideTree n) (maps : Area n → Fin n → Fin n) :
    Bool :=
  let H := fillAdhesions G d
  decide (∀ U ∈ d.bags, checkMinor G H U (maps U) = true)

theorem checkMinors_iff (sym : ∀ x y, G x y = G y x) :
    checkMinors G d maps = true ↔ ∀ U ∈ d.bags, MinorMap G (fillAdhesions G d) U (maps U) := by
  simp only [checkMinors,decide_eq_true_eq,checkMinor_iff sym]

theorem stitchGuide_checked (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (pass : checkMinors G d maps = true) :
    (∃ g, stitchGuide G k d = some g) ↔ TreewidthLE (fun x y => G x y = true) k :=
  stitchGuide_minors sym link all edges
    (fun U m => ⟨maps U,(checkMinors_iff sym).mp pass U m⟩)

end HasseJump.Frontier.Detour.Leaf
