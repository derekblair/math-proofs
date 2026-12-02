import Mathproofs.Combinatorics.TournamentDiameterFourAssembly
import Mathproofs.Combinatorics.TournamentDiameterFourMixedAligned
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

/-! Original labels and leaf ordinals for the general mixed-aligned case. -/

namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders
open Sumner.SignedWing (WingVertex WingArc)

variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]

private noncomputable def rankSplit {X : Type*} [Fintype X]
    (P : X → Prop) [DecidablePred P] :
    Fin (Fintype.card {x : X // P x}) ⊕ Fin (Fintype.card {x : X // ¬ P x}) ≃ X :=
  (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
    (Equiv.sumCompl P)

private theorem rankSplit_true {X : Type*} [Fintype X]
    (P : X → Prop) [DecidablePred P] (i : Fin (Fintype.card {x : X // P x})) :
    P (rankSplit P (.inl i)) :=
  ((Fintype.equivFin {x : X // P x}).symm i).property

private theorem rankSplit_false {X : Type*} [Fintype X]
    (P : X → Prop) [DecidablePred P] (i : Fin (Fintype.card {x : X // ¬ P x})) :
    ¬ P (rankSplit P (.inr i)) :=
  ((Fintype.equivFin {x : X // ¬ P x}).symm i).property

private theorem mixed_layout_order {sc sa tc ta : ℕ}
    {din dout : MixedCore sc sa tc ta → ℕ} (F : WingVertex din dout ≃ D) :
    Fintype.card D = 1 + ((sc+sa)+(tc+ta)) + (∑ k, din k) + (∑ k, dout k) := by
  have hc : Fintype.card (MixedCore sc sa tc ta) = 1+((sc+sa)+(tc+ta)) := by
    simp only [MixedCore,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] <;> omega
  calc
    Fintype.card D = Fintype.card (MixedCore sc sa tc ta) + (∑ k, din k) + (∑ k, dout k) :=
      layout_order F
    _ = _ := by rw [hc]

set_option maxHeartbeats 1000000 in
/-- Both directions of the actual core are present, and an actual aligned
    leaf exists. Reindex each genuine arm sign by crossing support, then
    transport the resulting sharp host copy back to the original labels. -/
theorem original_mixed_aligned_into_tournament {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (enter : ∃ k : ↥R.core, A k.val c)
    (leave : ∃ k : ↥R.core, A c k.val)
    (aligned : EncodedAligned R A E)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2 * Fintype.card D - 2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  classical
  let C := ↥R.core
  let k₀ : C := ⟨c,R.center⟩
  let Arms := {k : C // k ≠ k₀}
  let source (k : Arms) := A k.val.val c
  let Src := {k : Arms // source k}
  let Snk := {k : Arms // ¬ source k}
  let sp (k : Src) := 0 < E.outCount k.val.val
  let tp (k : Snk) := 0 < E.inCount k.val.val
  let sc := Fintype.card {k : Src // sp k}
  let sa := Fintype.card {k : Src // ¬ sp k}
  let tc := Fintype.card {k : Snk // tp k}
  let ta := Fintype.card {k : Snk // ¬ tp k}
  let SrcRank : Fin sc ⊕ Fin sa ≃ Src := rankSplit sp
  let SnkRank : Fin tc ⊕ Fin ta ≃ Snk := rankSplit tp
  let rr : (Fin sc ⊕ Fin sa) ⊕ (Fin tc ⊕ Fin ta) ≃ Arms :=
    (Equiv.sumCongr SrcRank SnkRank).trans (Equiv.sumCompl source)
  let h : MixedCore sc sa tc ta ≃ C :=
    (Equiv.optionCongr rr).trans (Equiv.optionSubtypeNe k₀)
  let din (k : MixedCore sc sa tc ta) := E.inCount (h k)
  let dout (k : MixedCore sc sa tc ta) := E.outCount (h k)
  have center : h none = k₀ := by
    change (Equiv.optionSubtypeNe k₀) none = k₀
    first | rfl | simp [Equiv.optionSubtypeNe]
  have armValue (x : (Fin sc ⊕ Fin sa) ⊕ (Fin tc ⊕ Fin ta)) :
      h (some x) = (rr x).val := by
    change (Equiv.optionSubtypeNe k₀) (some (rr x)) = (rr x).val
    first | rfl | simp [Equiv.optionSubtypeNe]
  have srcValue (i : Fin sc ⊕ Fin sa) : h (some (.inl i)) = (SrcRank i).val.val := by
    rw [armValue] <;> rfl
  have snkValue (i : Fin tc ⊕ Fin ta) : h (some (.inr i)) = (SnkRank i).val.val := by
    rw [armValue] <;> rfl
  have loopless (v : D) : ¬ A v v := fun he => asymm he he
  have armNe (k : Arms) : k.val.val ≠ c :=
    fun he => k.property (Subtype.ext he)
  have coreAdj (k : Arms) : G.Adj c k.val.val :=
    (R.coreEdge c R.center k.val.val k.val.property).mpr ⟨Or.inl rfl,(armNe k).symm⟩
  have srcDir (i : Fin sc ⊕ Fin sa) : A (h (some (.inl i))).val c := by
    rw [srcValue]
    exact (SrcRank i).property
  have snkDir (i : Fin tc ⊕ Fin ta) : A c (h (some (.inr i))).val := by
    rw [snkValue]
    rcases (orient c (SnkRank i).val.val.val).mp (coreAdj (SnkRank i).val) with yes | no
    · exact yes
    · exact ((SnkRank i).property no).elim
  have armValNe (x : (Fin sc ⊕ Fin sa) ⊕ (Fin tc ⊕ Fin ta)) :
      (h (some x)).val ≠ c := by
    cases x with
    | inl i => rw [srcValue]; exact armNe (SrcRank i).val
    | inr i => rw [snkValue]; exact armNe (SnkRank i).val
  have ctr : (h none).val = c := congrArg (fun x : C => x.val) center
  have heart (x y : MixedCore sc sa tc ta) :
      mixedArc x y ↔ A (h x).val (h y).val := by
    cases x with
    | none =>
      cases y with
      | none => simpa only [mixedArc,ctr,false_iff] using loopless c
      | some w =>
        cases w with
        | inl i =>
          simp only [mixedArc,ctr,false_iff]
          exact asymm (srcDir i)
        | inr i =>
          simp only [mixedArc,ctr,true_iff]
          exact snkDir i
    | some u =>
      cases y with
      | none =>
        cases u with
        | inl i =>
          simp only [mixedArc,ctr,true_iff]
          exact srcDir i
        | inr i =>
          simp only [mixedArc,ctr,false_iff]
          exact asymm (snkDir i)
      | some v =>
        have no : ¬ A (h (some u)).val (h (some v)).val := by
          intro he
          have a := (R.coreEdge _ (h (some u)).property _ (h (some v)).property).mp
            ((orient _ _).mpr (Or.inl he))
          exact a.1.elim (armValNe u) (armValNe v)
        cases u <;> cases v <;> simpa only [mixedArc,false_iff] using no
  have beforeSrc : ∃ k : Src, True := by
    obtain ⟨k,hk⟩ := enter
    have hn : k ≠ k₀ := fun he => loopless c (by simpa only [he] using hk)
    exact ⟨⟨⟨k,hn⟩,hk⟩,trivial⟩
  have beforeSnk : ∃ k : Snk, True := by
    obtain ⟨k,hk⟩ := leave
    have hn : k ≠ k₀ := fun he => loopless c (by simpa only [he] using hk)
    exact ⟨⟨⟨k,hn⟩,asymm hk⟩,trivial⟩
  have asrc : 0 < sc+sa := by
    obtain ⟨v,_⟩ := beforeSrc
    cases SrcRank.symm v with
    | inl i => have := i.isLt; omega
    | inr i => have := i.isLt; omega
  have bsnk : 0 < tc+ta := by
    obtain ⟨v,_⟩ := beforeSnk
    cases SnkRank.symm v with
    | inl i => have := i.isLt; omega
    | inr i => have := i.isLt; omega
  have inPositive (i : Fin tc) : 0 < din (some (.inr (.inl i))) := by
    change 0 < E.inCount (h (some (.inr (.inl i))))
    rw [snkValue]
    exact rankSplit_true tp i
  have inZero (i : Fin ta) : din (some (.inr (.inr i))) = 0 := by
    change E.inCount (h (some (.inr (.inr i)))) = 0
    rw [snkValue]
    exact Nat.eq_zero_of_not_pos (rankSplit_false tp i)
  have outPositive (i : Fin sc) : 0 < dout (some (.inl (.inl i))) := by
    change 0 < E.outCount (h (some (.inl (.inl i))))
    rw [srcValue]
    exact rankSplit_true sp i
  have outZero (i : Fin sa) : dout (some (.inl (.inr i))) = 0 := by
    change E.outCount (h (some (.inl (.inr i)))) = 0
    rw [srcValue]
    exact Nat.eq_zero_of_not_pos (rankSplit_false sp i)
  have align : 0 < mixedAlignedIn din ∨ 0 < mixedAlignedOut dout := by
    obtain ⟨k,a | a | a⟩ := aligned
    · have hk : k = k₀ := Subtype.ext a.1
      have hn : 0 < din none + dout none := by
        change 0 < E.inCount (h none) + E.outCount (h none)
        rw [center,← hk]
        exact a.2
      simp only [mixedAlignedIn,mixedAlignedOut]
      omega
    · have hn : k ≠ k₀ := fun he => loopless c (by simpa only [he] using a.1)
      let sr : Src := ⟨⟨k,hn⟩,a.1⟩
      let i := SrcRank.symm sr
      have hi : h (some (.inl i)) = k := by
        rw [srcValue]
        simp [i,sr]
      have hv : 0 < din (some (.inl i)) := by
        change 0 < E.inCount (h (some (.inl i)))
        rw [hi]
        exact a.2
      have hd : din (some (.inl i)) ≤ ∑ j : Fin sc ⊕ Fin sa, din (some (.inl j)) :=
        Finset.single_le_sum (f := fun j : Fin sc ⊕ Fin sa => din (some (.inl j)))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      left
      unfold mixedAlignedIn
      omega
    · have hn : k ≠ k₀ := fun he => loopless c (by simpa only [he] using a.1)
      let sk : Snk := ⟨⟨k,hn⟩,asymm a.1⟩
      let i := SnkRank.symm sk
      have hi : h (some (.inr i)) = k := by
        rw [snkValue]
        simp [i,sk]
      have hv : 0 < dout (some (.inr i)) := by
        change 0 < E.outCount (h (some (.inr i)))
        rw [hi]
        exact a.2
      have hd : dout (some (.inr i)) ≤ ∑ j : Fin tc ⊕ Fin ta, dout (some (.inr j)) :=
        Finset.single_le_sum (f := fun j : Fin tc ⊕ Fin ta => dout (some (.inr j)))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      right
      unfold mixedAlignedOut
      omega
  let F := (layoutMap h (fun _ => rfl) (fun _ => rfl) :
    WingVertex din dout ≃ WingVertex E.inCount E.outCount).trans E.labels
  have count : Fintype.card D = 1 + ((sc+sa)+(tc+ta)) + (∑ k, din k) + (∑ k, dout k) :=
    mixed_layout_order F
  have arcs (u v : WingVertex din dout) :
      WingArc mixedArc din dout u v ↔ A (F u) (F v) :=
    (layoutMap_exact h (fun _ => rfl) (fun _ => rfl) heart u v).trans (E.exactArcs _ _)
  have room : 2*(∑ k, din k)+2*((sc+sa)+(tc+ta))+2*(∑ k,dout k) ≤ host.card := by omega
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq room
  obtain ⟨f,hf⟩ := mixed_aligned_embedding B T U sc sa tc ta din dout asrc bsnk
    inPositive inZero outPositive outZero align card
  let incl : ↥U ↪ ↥host := ⟨fun u => ⟨u.val,sub u.property⟩, by
    intro u v e
    exact Subtype.ext (congrArg (fun w : ↥host => w.val) e)⟩
  let g : D ↪ ↥host := F.symm.toEmbedding.trans (f.trans incl)
  refine ⟨g,?_⟩
  intro u v he
  change B (f (F.symm u)).val (f (F.symm v)).val
  apply hf
  exact (arcs _ _).mpr (by simpa only [Equiv.apply_symm_apply] using he)

/-- The sharp bound for genuine finite oriented trees of diameter at most four,
    stated on their original labels and allowing any larger finite tournament. -/
theorem oriented_tree_diameter_four_sharp_host {G : SimpleGraph D}
    (tree : G.IsTree) (diameter : G.diam ≤ 4) (order : 2 ≤ Fintype.card D)
    (A : D → D → Prop) (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  apply diameter_four_with_mixed_bridge tree diameter order A orient asymm B T host budget
  intro c R E enter leave al
  exact original_mixed_aligned_into_tournament R A E orient asymm enter leave al B T host budget

#print axioms Sumner.DiameterFour.original_mixed_aligned_into_tournament
#print axioms Sumner.DiameterFour.oriented_tree_diameter_four_sharp_host
end Sumner.DiameterFour
