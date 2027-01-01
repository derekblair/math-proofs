import MathProofs.HasseJump.BagLeafAdhesionWidths
import MathProofs.HasseJump.BagLeafSmallRoot

/-! # Executable recovery over guide adhesions

Run the small-bag reader once per original position, including every
fork. The only names prescribed at a local root are those shared
with its parent. The result decides the graph completed on adhesions,
and the original graph when all the adhesions are cliques.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P B : Area n}
  {d g l r : GuideTree n}

def weave (G : Fin n → Fin n → Bool) (k : ℕ) : GuideTree n → Area n → Option (GuideTree n)
  | .tip U, P => smallRoot G U (P ∩ U) k
  | .fork W l r, P =>
    match smallRoot G W (P ∩ W) k, weave G k l W, weave G k r W with
    | some t, some a, some b => some (glueAt W l r t a b)
    | _, _, _ => none

theorem weave_fork :
    weave G k (.fork B l r) P = some g ↔
      ∃ t a b, smallRoot G B (P ∩ B) k = some t ∧ weave G k l B = some a ∧
        weave G k r B = some b ∧ glueAt B l r t a b = g := by
  cases et : smallRoot G B (P ∩ B) k <;>
    cases el : weave G k l B <;> cases er : weave G k r B <;>
    simp [weave,et,el,er]

theorem localPiece_of_smallRoot (sym : ∀ x y, G x y = G y x)
    (h : smallRoot G B (P ∩ B) k = some g) : LocalPiece G k B P g := by
  obtain ⟨l,names,c,s,up⟩ := smallRoot_some sym h
  exact ⟨l,names,c,s,up⟩

theorem weave_some (sym : ∀ x y, G x y = G y x) (link : d.Linked)
    (cl : CliqueAdhesions G d P) (h : weave G k d P = some g) :
    Glued G k d P g := by
  induction d generalizing P g with
  | tip U =>
    rw [weave] at h
    exact (localPiece_of_smallRoot sym h).tip
  | fork W l r il ir =>
    obtain ⟨t,a,b,ht,ha,hb,rfl⟩ := weave_fork.mp h
    exact Glued.fork link cl (localPiece_of_smallRoot sym ht)
      (il link.1 cl.left ha) (ir link.2.1 cl.right hb)

theorem weave_complete (sym : ∀ x y, G x y = G y x) (cl : CliqueAdhesions G d P)
    (widths : LocalWidths G k d) : ∃ g, weave G k d P = some g := by
  induction d generalizing P with
  | tip U =>
    obtain ⟨t,a⟩ := localPiece_of_width (U := U) (P := P)
      (widths U (mem_singleton_self _)) (cl _ (incoming_mem (.tip U) P))
    rw [weave]
    exact smallRoot_exists sym a.linked a.names a.covers a.small a.up
  | fork W l r il ir =>
    obtain ⟨_,p⟩ := localPiece_of_width (U := W) (P := P)
      (widths W (mem_insert_self _ _)) (cl _ (incoming_mem (.fork W l r) P))
    obtain ⟨t,ht⟩ := smallRoot_exists sym p.linked p.names p.covers p.small p.up
    obtain ⟨a,ha⟩ := il cl.left (fun _ m => widths _ (mem_insert_of_mem (mem_union_left _ m)))
    obtain ⟨b,hb⟩ := ir cl.right (fun _ m => widths _ (mem_insert_of_mem (mem_union_right _ m)))
    exact ⟨_,weave_fork.mpr ⟨t,a,b,ht,ha,hb,rfl⟩⟩

def stitchGuide (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n) : Option (GuideTree n) :=
  weave (fillAdhesions G d) k d ∅

theorem stitchGuide_some (sym : ∀ x y, G x y = G y x) (link : d.Linked) (edges : d.Covers G)
    (h : stitchGuide G k d = some g) :
    g.Linked ∧ g.names = d.names ∧ g.Covers (fillAdhesions G d) ∧ g.Covers G ∧ Small k g := by
  have a := weave_some (fillAdhesions_sym sym) link complete_adhesions h
  have c := a.covers (covers_fillAdhesions edges)
  exact ⟨a.linked,a.names,c,c.mono (fun _ _ _ _ e => fillAdhesions_iff.mpr (.inl e)),a.small⟩

theorem stitchGuide_iff (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    (∃ g, stitchGuide G k d = some g) ↔
      TreewidthLE (fun x y => fillAdhesions G d x y = true) k := by
  constructor
  · rintro ⟨_,h⟩
    exact (weave_some (fillAdhesions_sym sym) link complete_adhesions h).width all
      (covers_fillAdhesions edges)
  intro width
  exact weave_complete (fillAdhesions_sym sym) complete_adhesions (localWidths_of_width width)

theorem stitchGuide_cliques (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (cl : CliqueAdhesions G d ∅) :
    (∃ g, stitchGuide G k d = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  simpa only [fillAdhesions_eq cl] using (stitchGuide_iff (k := k) sym link all edges)

end HasseJump.Frontier.Detour.Leaf
