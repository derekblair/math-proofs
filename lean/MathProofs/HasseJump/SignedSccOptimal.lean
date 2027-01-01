import MathProofs.HasseJump.SignedSccMinimal
import MathProofs.HasseJump.SignedSccWidth

/-! # Simultaneous minima over all admissible layer assignments

A preliminary cut along any allowed layers leaves the strong components
unchanged. Applying both probe bounds to that cut therefore compares the
automatic choice with every permitted partition, including after interval
thinning. The claim concerns the structural parameters of these probes.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source)

variable (x : Source) (f : Fin x.1.code.N → ℕ)

def layerOrder : Poset where
  code := ⟨x.1.code.N,fun a b => x.1.code.lt a b && decide (f a = f b)⟩
  isPoset := by
    show IsStrictOrder _ (fun a b : Fin x.1.code.N =>
      (x.1.code.lt a b && decide (f a = f b)) = true)
    refine { irrefl := fun a h => x.1.isPoset.irrefl a (Bool.and_eq_true_iff.mp h).1,
             trans := ?_ }
    intro a b c h g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h g ⊢
    exact ⟨x.1.isPoset.trans a b c h.1 g.1,h.2.trans g.2⟩

def splitAt : Source := (layerOrder x f,x.2)

theorem split_rel (a b : Fin x.1.code.N) :
    (splitAt x f).1.code.rel a b ↔ x.1.code.rel a b ∧ f a = f b := by
  change (x.1.code.lt a b && decide (f a = f b)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq] <;> exact Iff.rfl

private theorem within_layer (ok : Layers x f) (a b : Fin x.1.code.N)
    (p : Reach x a b) (same : f a = f b) : Reach (splitAt x f) a b := by
  have one (u v : Fin x.1.code.N)
      (e : u = v ∨ x.1.code.rel u v ∨ (Covers x.1.code.rel v u ∧ 0 ≤ wt x (v,u)))
      (eq : f u = f v) : Reach (splitAt x f) u v := by
    rcases e with rfl | uv | ⟨vu,g⟩
    · exact reflexive (splitAt x f) _
    · exact forward (splitAt x f) u v ((split_rel x f u v).mpr ⟨uv,eq⟩)
    · exact backward (splitAt x f) v u ((Strata.internal ok.1 (split_rel x f) v u).mpr ⟨vu,eq.symm⟩) g
  unfold Reach at p
  induction p with
  | single e => exact one _ _ e same
  | @tail i j path e ih =>
    have l := layers_mono x ok (a := a) (b := i) path
    have r := layers_mono x ok (a := i) (b := j) (Relation.TransGen.single e)
    have eq := le_antisymm l (r.trans same.ge)
    exact Relation.TransGen.trans (ih eq) (one i j e (eq.symm.trans same))

theorem same_split (ok : Layers x f) (a b : Fin x.1.code.N) :
    label (splitAt x f) a.val = label (splitAt x f) b.val ↔ label x a.val = label x b.val := by
  constructor
  · intro same
    apply (forced_iff x a b).mpr
    intro g good
    apply (forced_iff (splitAt x f) a b).mp same g
    refine ⟨fun u v e => good.1 u v ((split_rel x f u v).mp e).1,?_⟩
    exact fun u v e => good.2 u v ((Strata.internal ok.1 (split_rel x f) u v).mp e).1
  · intro same
    have eq := (forced_iff x a b).mp same f ok
    obtain ⟨p,q⟩ := (same_iff x a b).mp same
    exact (same_iff (splitAt x f) a b).mpr ⟨within_layer x f ok a b p eq,within_layer x f ok b a q eq.symm⟩

private theorem equal_cut (s : Fin x.1.code.N → Fin x.1.code.N → Bool)
    (h : ∀ a b, s a b = true ↔ (order x).code.rel a b) :
    (⟨x.1.code.N,s⟩ : PosetCode) = (order x).code := by
  have eq : s = (order x).code.lt := funext fun a => funext fun b => Bool.eq_iff_iff.mpr (h a b)
  rw [eq] <;> rfl

theorem absorbs (ok : Layers x f) : cut (splitAt x f) = cut x := by
  refine Prod.ext (Poset.code_injective (equal_cut x (order (splitAt x f)).code.lt ?_)) rfl
  intro a b
  change (order (splitAt x f)).code.rel a b ↔ (order x).code.rel a b
  have split := rel_iff (splitAt x f) a b
  have base := rel_iff x a b
  have layer := split_rel x f a b
  have labels := same_split x f ok a b
  constructor
  · intro h
    obtain ⟨edge,same⟩ := split.mp h
    exact base.mpr ⟨(layer.mp edge).1,labels.mp same⟩
  · intro h
    obtain ⟨edge,same⟩ := base.mp h
    exact split.mpr ⟨layer.mpr ⟨edge,(forced_iff x a b).mp same f ok⟩,labels.mpr same⟩

theorem minimizes (ok : Layers x f) :
    width x ≤ Interval.width (splitAt x f) ∧ side x ≤ Interval.side (splitAt x f) := by
  have h := improves (splitAt x f)
  unfold width side at h
  rw [absorbs x f ok] at h
  exact h

theorem attains : splitAt x (fun i => label x i.val) = cut x := by
  refine Prod.ext (Poset.code_injective (equal_cut x (layerOrder x (fun i => label x i.val)).code.lt
    ?_)) rfl
  exact fun a b => (split_rel x (fun i => label x i.val) a b).trans (rel_iff x a b).symm

end HasseJump.Clique.Active.Scc
