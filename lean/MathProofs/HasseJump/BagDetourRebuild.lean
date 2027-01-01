import MathProofs.HasseJump.BagDetourEnvelope
import MathProofs.HasseJump.BagDetourDecision

/-! # Rebuilding bags inside an envelope

Regions follow the original Hasse edges. The stronger relation is
used to find a pivot and to control each bag. Retain this invariant
when passing from tree positions to decomposition nodes.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset BagTree Completion
open Atoms.Incident (Border)
open Slices (part tag)
open scoped Classical

variable {P : Poset} {k : ℕ} {H : Fin P.code.N → Fin P.code.N → Prop}
  {S B : Finset (Fin P.code.N)}

private theorem envelope_choice (e : Detour.Envelope (graph P) k H)
    (cl : CliqueOn H B) {i : ℕ} (ne : (part P B i).Nonempty) :
    (choices P H (part P B i) B).Nonempty := by
  have sub (x y) (a : HasseAdj P.code.rel x y) : H x y :=
    e.contains x y ((graph_iff P x y).mpr a)
  have con : ConnectedSet H (part P B i) := by
    intro p start move
    exact Slices.connected P B i p start fun x mx y my px a =>
      move x mx y my px (a.imp (sub x y) (sub y x))
  have inc : contacts P (part P B i) B ⊆ B := filter_subset _ _
  have hit : CliqueOn H (contacts P (part P B i) B) :=
    fun x mx y my => cl x (inc mx) y (inc my)
  obtain ⟨z,mz,ok⟩ := e.pivot con ne hit (by
    intro b mb
    obtain ⟨x,hx,a⟩ := (mem_filter.mp mb).2
    exact ⟨x,hx,sub x b a⟩)
  exact ⟨z,mem_filter.mpr ⟨mz,ok⟩⟩

private theorem envelope_region (e : Detour.Envelope (graph P) k H) (fuel : ℕ)
    (cl : CliqueOn H B) (sep : Disjoint S B) (fence : Border P S B)
    (room : S.card < fuel) :
    ∃ U : BagTree (Fin P.code.N), CoversRegion (HasseAdj P.code.rel) U (S ∪ B) ∧
      U.look [] = row B ∧ ∀ p, CliqueOn H (U.look p).toFinset := by
  induction fuel generalizing S B with
  | zero => omega
  | succ j ih =>
    have top : CliqueOn H (row B).toFinset := by
      rw [row_set]
      exact cl
    rcases S.eq_empty_or_nonempty with eq | ne
    · subst S
      refine ⟨.tip (row B),?_,rfl,?_⟩
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      rintro (_ | ⟨a,p⟩)
      · exact top
      simp [BagTree.look,CliqueOn]
    let D := part P B (tag P B (S.min' ne))
    have info := component sep fence (S.min'_mem ne)
    have sub : D ⊆ S := info.2.1
    have ok : (choices P H D B).Nonempty := envelope_choice e cl info.1
    obtain ⟨z,chosen⟩ := ok
    let C := insert z (contacts P D B)
    obtain ⟨mz,zc,cap,next,dis,left,cross⟩ := Completion.step sep sub info.2.2.1 chosen
    obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
      sep sub mz zc cap (fun x hx y hy a => cross x hx y hy (a.elim id Or.symm))
    change S.card = (D.erase z).card + (S \ D).card + 1 at count
    obtain ⟨l,hl,rl,cll⟩ := ih (S := D.erase z) (B := C) next dis left (by omega)
    obtain ⟨r,hr,rr,clr⟩ := ih (S := S \ D) (B := B) cl
      (sep.mono_left (show S \ D ⊆ S from sdiff_subset)) info.2.2.2 (by omega)
    refine ⟨.fork (row B) l r,?_,rfl,?_⟩
    · refine CoversRegion.fork (X := B) (L := D.erase z ∪ C) (R := (S \ D) ∪ B)
        (row_nd B) (row_set B) subset_union_right cover meet edges hl ?_ hr ?_
      · intro x hx
        rw [rl,← List.mem_toFinset,row_set]
        exact atLeft x hx
      · intro x hx
        rw [rr,← List.mem_toFinset,row_set]
        exact (mem_inter.mp hx).2
    rintro (_ | ⟨a,p⟩)
    · exact top
    cases a
    · exact cll p
    · exact clr p

/-- Use the prefix forest of the constructed tree so that each node
has exactly its original bag. -/
theorem rebuild (e : Detour.Envelope (graph P) k H) :
    ∃ T : Decomposition (HasseAdj P.code.rel) k, ∀ i, CliqueOn H (T.bag i) := by
  obtain ⟨U,full,_,cl⟩ := envelope_region e (S := univ) (B := ∅) (P.code.N+1)
    (by simp [CliqueOn]) (by simp) (by simp [Border]) (by simp)
  rw [union_empty] at full
  let I := ↥U.paths
  obtain ⟨F,anc⟩ := forest_of_order (G := fun _ _ : I => False) (d := Fintype.card I)
    (fun i j => j.val <+: i.val) (fun _ => List.prefix_refl _)
    (fun a b => b.trans a)
    (fun a b => Subtype.ext (b.eq_of_length (le_antisymm b.length_le a.length_le)))
    (fun a b => List.prefix_or_prefix_of_prefix b a)
    (fun _ _ a => a.elim) (fun _ s _ => card_le_univ s)
  choose top ht using fun x => full.home x (mem_univ x)
  let home : Fin P.code.N → I := fun x => ⟨top x,path_of_mem (ht x).here⟩
  let bag : I → Finset (Fin P.code.N) := fun i => (U.look i.val).toFinset
  have labels (i : I) : CliqueOn H (bag i) := cl i.val
  have mem (i : I) (x : Fin P.code.N) : x ∈ bag i ↔ x ∈ U.look i.val := List.mem_toFinset
  refine ⟨⟨I,inferInstance,Fintype.card I,F,bag,fun i => e.small (labels i),
    home,?_,?_,?_,?_⟩,labels⟩
  · exact fun x => (mem _ _).mpr (ht x).here
  · exact fun i x hx => (anc i (home x)).mpr ((ht x).above i.val ((mem i x).mp hx))
  · intro i j x hx ij jx
    exact (mem j x).mpr ((ht x).between i.val ((mem i x).mp hx) j.val
      ((anc j (home x)).mp jx) ((anc i j).mp ij))
  · intro x y a
    obtain ⟨p,hx,hy⟩ := full.edge x (mem_univ x) y (mem_univ y) a
    let i : I := ⟨p,path_of_mem hx⟩
    exact ⟨i,(mem i x).mpr hx,(mem i y).mpr hy⟩

end HasseJump.Frontier.Exact.Corridor
