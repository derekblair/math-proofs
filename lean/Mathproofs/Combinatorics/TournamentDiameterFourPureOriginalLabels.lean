import Mathproofs.Combinatorics.TournamentDiameterFourPureCore
import Mathproofs.Combinatorics.TournamentDiameterFourOriginalLabels
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

/-! No packed or indexed source assumptions for the pure-core case. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament)
open Sumner.SignedWing (WingVertex WingArc)

variable {D V : Type*} [DecidableEq D] [Fintype D] [DecidableEq V]

private def pureArc (outward : Bool) {K : Type*} (u v : Option K) : Prop :=
  if outward then pureOutArc u v else pureOutArc v u

/-- Reindex the actual positive crossing-arm support before its complement,
    while keeping every original leaf ordinal and every original arc. -/
theorem original_pure_layout {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (outward : Bool)
    (pure : ∀ k : ↥R.core, k.val ≠ c →
      if outward then A c k.val else A k.val c)
    (arm : ∃ k : ↥R.core, k.val ≠ c) :
    ∃ s t, ∃ din dout : PureCore s t → ℕ,
      ∃ F : WingVertex din dout ≃ D,
      0 < s+t ∧
      (∀ i, 0 < (if outward then din else dout) (some (.inl i))) ∧
      (∀ i, (if outward then din else dout) (some (.inr i)) = 0) ∧
      Fintype.card D = 1+(s+t)+(∑ k, din k)+(∑ k, dout k) ∧
      ∀ p q, WingArc (pureArc outward) din dout p q ↔ A (F p) (F q) := by
  classical
  let C := ↥R.core
  let k₀ : C := ⟨c,R.center⟩
  let Arms := {k : C // k ≠ k₀}
  let d (k : Arms) := if outward then E.inCount k.val else E.outCount k.val
  let P := {k : Arms // 0 < d k}
  let Q := {k : Arms // ¬ 0 < d k}
  let s := Fintype.card P
  let t := Fintype.card Q
  let pe : Fin s ≃ P := (Fintype.equivFin P).symm
  let qe : Fin t ≃ Q := (Fintype.equivFin Q).symm
  let arms : Fin s ⊕ Fin t ≃ Arms :=
    (Equiv.sumCongr pe qe).trans (Equiv.sumCompl (fun k : Arms => 0 < d k))
  let h : PureCore s t ≃ C :=
    (Equiv.optionCongr arms).trans (Equiv.optionSubtypeNe k₀)
  have center : (h none).val = c := by
    change ((Equiv.optionSubtypeNe k₀) none).val = c
    first | rfl | simp [Equiv.optionSubtypeNe,k₀]
  have armVal (i : Fin s ⊕ Fin t) : h (some i) = (arms i).val := by
    change (Equiv.optionSubtypeNe k₀) (some (arms i)) = (arms i).val
    first | rfl | simp [Equiv.optionSubtypeNe]
  have ne (i : Fin s ⊕ Fin t) : (h (some i)).val ≠ c := by
    intro he
    exact (arms i).property (Subtype.ext ((congrArg Subtype.val (armVal i)).symm.trans he))
  let din (j : PureCore s t) := E.inCount (h j)
  let dout (j : PureCore s t) := E.outCount (h j)
  have demand (i : Fin s ⊕ Fin t) :
      (if outward then din else dout) (some i) = d (arms i) := by
    cases outward <;> simp [din,dout,d,armVal]
  have hp (i : Fin s) : 0 < (if outward then din else dout) (some (.inl i)) := by
    rw [demand]
    change 0 < d (pe i).val
    exact (pe i).property
  have hq (i : Fin t) : (if outward then din else dout) (some (.inr i)) = 0 := by
    rw [demand]
    change d (qe i).val = 0
    have hh := (qe i).property
    omega
  have pos : 0 < s+t := by
    obtain ⟨k,hk⟩ := arm
    let a : Arms := ⟨k,fun e => hk (congrArg Subtype.val e)⟩
    cases arms.symm a with
    | inl i => have hh := i.isLt; omega
    | inr i => have hh := i.isLt; omega
  have hex (j k : PureCore s t) :
      pureArc outward j k ↔ A (h j).val (h k).val := by
    have hloop (u : D) : ¬ A u u := fun e => asymm e e
    cases j with
    | none =>
      cases k with
      | none => cases outward <;> simp [pureArc,pureOutArc,hloop]
      | some k =>
        have ha := pure (h (some k)) (ne k)
        cases outward <;> simp only [Bool.false_eq_true,if_false,if_true,pureArc,
          pureOutArc,center] at ha ⊢
        · exact ⟨False.elim,asymm ha⟩
        · exact ⟨fun _ => ha,fun _ => trivial⟩
    | some j =>
      cases k with
      | none =>
        have ha := pure (h (some j)) (ne j)
        cases outward <;> simp only [Bool.false_eq_true,if_false,if_true,pureArc,
          pureOutArc,center] at ha ⊢
        · exact ⟨fun _ => ha,fun _ => trivial⟩
        · exact ⟨False.elim,asymm ha⟩
      | some k =>
        have hnone : ¬ A (h (some j)).val (h (some k)).val := by
          intro hA
          have hh := (R.coreEdge _ (h (some j)).property _ (h (some k)).property).mp
            ((orient _ _).mpr (Or.inl hA))
          exact hh.1.elim (ne j) (ne k)
        cases outward <;> simp [pureArc,pureOutArc,hnone]
  let F := (layoutMap h (fun _ => rfl) (fun _ => rfl) :
    WingVertex din dout ≃ WingVertex E.inCount E.outCount).trans E.labels
  refine ⟨s,t,din,dout,F,pos,hp,hq,?_,?_⟩
  · have hc : Fintype.card (PureCore s t) = 1+(s+t) := by
      simp only [PureCore,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] <;> omega
    calc
      Fintype.card D = Fintype.card (PureCore s t) + (∑ k, din k) + (∑ k, dout k) :=
        layout_order F
      _ = _ := by rw [hc]
  · intro p q
    exact (layoutMap_exact h (fun _ => rfl) (fun _ => rfl) hex p q).trans (E.exactArcs _ _)

/-- An arbitrary-label finite oriented pure-center rooted layout, with
    a sharp host budget stated in terms of its original finite vertex type. -/
theorem original_pure_into_tournament {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (outward : Bool)
    (pure : ∀ k : ↥R.core, k.val ≠ c →
      if outward then A c k.val else A k.val c)
    (arm : ∃ k : ↥R.core, k.val ≠ c)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  obtain ⟨s,t,din,dout,F,pos,hp,hq,ord,hArc⟩ :=
    original_pure_layout R A E orient asymm outward pure arm
  have room : 2*(∑ k, din k)+2*(s+t)+2*(∑ k, dout k) ≤ host.card := by omega
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq room
  have cp : ∃ f : WingVertex din dout ↪ ↥U, ∀ u v,
      WingArc (pureArc outward) din dout u v → B (f u).val (f v).val := by
    cases outward
    · exact pure_in_host_embedding B T U s t din dout pos hp hq card
    · exact pure_out_host_embedding B T U s t din dout pos hp hq card
  obtain ⟨f,hf⟩ := cp
  let incl : ↥U ↪ ↥host :=
    ⟨fun u => ⟨u.val,sub u.property⟩, by
      intro u v hv
      exact Subtype.ext (congrArg (fun w : ↥host => w.val) hv)⟩
  let g := F.symm.toEmbedding.trans (f.trans incl)
  refine ⟨g,?_⟩
  intro u v e
  change B (f (F.symm u)).val (f (F.symm v)).val
  apply hf
  exact (hArc _ _).mpr (by simpa using e)

/-- A pure center in original coordinates. Directly attached leaves are
    not arms, and impose no restriction on their directed edge. -/
def OriginalPureCenter (G : SimpleGraph D) (A : D → D → Prop)
    (c : D) (outward : Bool) : Prop :=
  (∀ v, G.dist c v ≤ 2) ∧
  (∀ k, G.Adj c k → (∃ z, z ≠ c ∧ G.Adj k z) →
    if outward then A c k else A k c)

/-- Raw finite oriented tree with a pure center, independent of all
    encoding choices. The zero-arm case is sent to signed-star embedding. -/
theorem original_pure_of_edges {G : SimpleGraph D}
    (tree : G.IsTree) (A : D → D → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (c : D) (outward : Bool) (hp : OriginalPureCenter G A c outward)
    (order : 2 ≤ Fintype.card D)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  classical
  obtain ⟨R⟩ := radius_two_leaf_core tree c hp.1
  by_cases arm : ∃ k : ↥R.core, k.val ≠ c
  · obtain ⟨E⟩ := encode_rooted_leaf_core R A orient asymm
    apply original_pure_into_tournament R A E orient asymm outward _ arm B T host budget
    intro k hn
    have he : G.Adj c k.val :=
      (R.coreEdge c R.center k.val k.property).mpr ⟨Or.inl rfl,hn.symm⟩
    obtain ⟨z,hz,hk⟩ := R.armLeaf k.val k.property hn
    exact hp.2 k.val he ⟨z,fun e => hz (by simpa only [e] using R.center),hk⟩
  · have singleton (k : ↥R.core) : k.val = c := by
      by_contra he
      exact arm ⟨k,he⟩
    have star (u : D) : u = c ∨ G.Adj c u := by
      by_cases hu : u ∈ R.core
      · exact Or.inl (singleton ⟨u,hu⟩)
      · have he : R.parent u = c := singleton ⟨R.parent u,R.parentIn u hu⟩
        exact Or.inr (((R.leafEdge u hu c).mpr he.symm).symm)
    exact original_signed_star_into_tournament tree A orient asymm c star order B T host budget

#print axioms Sumner.DiameterFour.original_pure_layout
#print axioms Sumner.DiameterFour.original_pure_into_tournament

#print axioms Sumner.DiameterFour.original_pure_of_edges

end Sumner.DiameterFour
