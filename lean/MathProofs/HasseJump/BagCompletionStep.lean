import MathProofs.HasseJump.BagCompletionClique
import MathProofs.HasseJump.BagAtomLocalWidth

/-! # One step of tape extraction

Take a component in the original graph, even though the clique test
uses the completed graph. The completed edges never change a region.
-/

namespace HasseJump.Frontier.Exact.Completion
open HasseTreedepth Param Finset
open Atoms.Incident (Border)
open Slices (part tag mem_part tag_link constant_on)
open scoped Classical
noncomputable section

variable (P : Poset) (H : Fin P.code.N → Fin P.code.N → Prop)

def contacts (D B : Finset (Fin P.code.N)) :=
  B.filter fun y => ∃ x ∈ D, HasseAdj P.code.rel x y

def choices (D B : Finset (Fin P.code.N)) :=
  D.filter fun z => CliqueOn H (insert z (contacts P D B))

variable {P H} {S D B : Finset (Fin P.code.N)} {a z : Fin P.code.N}

theorem component (sep : Disjoint S B) (fence : Border P S B) (ma : a ∈ S) :
    let U := part P B (tag P B a)
    U.Nonempty ∧ U ⊆ S ∧ Border P U (contacts P U B) ∧ Border P (S \ U) B := by
  let i := tag P B a
  let U := part P B i
  have sub : U ⊆ S := by
    intro x hx
    refine (constant_on P B (fun y => y ∈ S) ?_ (show tag P B a = i from rfl)
      ((mem_part _ _ _ _).mp hx).2).mp ma
    intro u _ v e
    rcases e with eq | ⟨⟨nu,nv⟩,edge⟩
    · rw [eq]
    exact ⟨fun m => Classical.byContradiction fun out => nv (fence u m v out edge),
      fun m => Classical.byContradiction fun out => nu (fence v m u out (Or.symm edge))⟩
  have out : Border P U (contacts P U B) := by
    intro x hx y ny edge
    obtain ⟨nx,eq⟩ := (mem_part _ _ _ _).mp hx
    refine mem_filter.mpr ⟨?_,x,hx,edge⟩
    by_contra miss
    have same := tag_link P B (x := x) (y := y) (.inr ⟨⟨nx,miss⟩,edge⟩)
    exact ny ((mem_part P B i y).mpr ⟨miss,same.symm.trans eq⟩)
  refine ⟨⟨a,(mem_part P B i a).mpr ⟨disjoint_left.mp sep ma,rfl⟩⟩,sub,out,?_⟩
  intro x hx y ny edge
  obtain ⟨sx,nx⟩ := mem_sdiff.mp hx
  by_cases sy : y ∈ S
  · have dy : y ∈ U := Classical.byContradiction fun m => ny (mem_sdiff.mpr ⟨sy,m⟩)
    exact (disjoint_left.mp sep sx (mem_filter.mp (out y dy x nx (Or.symm edge))).1).elim
  exact fence x sx y sy edge

theorem available {k : ℕ} [DecidableRel H] {r : Fin P.code.N → Fin P.code.N → Bool}
    (h : Frontier.Valid H r k) (closed : Sealed H k) (sub : Inside (HasseAdj P.code.rel) H)
    (cl : CliqueOn H B) {i : ℕ} (ne : (part P B i).Nonempty) :
    (choices P H (part P B i) B).Nonempty := by
  have con : ConnectedSet H (part P B i) := by
    intro p start step
    exact Slices.connected P B i p start fun x mx y my px e =>
      step x mx y my px (e.imp (sub x y) (sub y x))
  have inc : contacts P (part P B i) B ⊆ B := filter_subset _ _
  have small : CliqueOn H (contacts P (part P B i) B) :=
    fun x mx y my => cl x (inc mx) y (inc my)
  obtain ⟨z,mz,good⟩ := entrance h closed con ne small (by
    intro y hy
    obtain ⟨x,hx,e⟩ := (mem_filter.mp hy).2
    exact ⟨x,hx,sub x y e⟩)
  exact ⟨z,mem_filter.mpr ⟨mz,good⟩⟩

theorem step (sep : Disjoint S B) (sub : D ⊆ S) (cross : Border P D (contacts P D B))
    (mz : z ∈ choices P H D B) :
    let C := insert z (contacts P D B)
    z ∈ D ∧ z ∈ C ∧ C ⊆ insert z B ∧ CliqueOn H C ∧
      Disjoint (D.erase z) C ∧ Border P (D.erase z) C ∧ Border P D C := by
  have inc : contacts P D B ⊆ B := filter_subset _ _
  refine ⟨(mem_filter.mp mz).1,mem_insert_self _ _,
    insert_subset (mem_insert_self _ _) (fun _ m => mem_insert_of_mem (inc m)),
    (mem_filter.mp mz).2,disjoint_left.mpr ?_,?_,?_⟩
  · intro x hx cx
    obtain ⟨diff,dx⟩ := mem_erase.mp hx
    exact disjoint_left.mp sep (sub dx) (inc ((mem_insert.mp cx).resolve_left diff))
  · intro x hx y out e
    by_cases eq : y = z
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (cross _ (mem_of_mem_erase hx) y
      (fun m => out (mem_erase.mpr ⟨eq,m⟩)) e)
  · exact fun x hx y out e => mem_insert_of_mem (cross x hx y out e)

end
end HasseJump.Frontier.Exact.Completion
