import MathProofs.HasseJump.SlotShadowSpec
import MathProofs.HasseJump.SlotShadowCost
import MathProofs.HasseJump.SlotSyntaxIndexCost

/-! # The remaining compiler interface

Only one irredundant anonymous expression is presented to the emitter.
It may choose any layout and instruction sequence yielding the required
unconditioned size counts. The grid, normalization, optimum selection
and index machinery are independent of those choices.
-/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Extrema.Program (Packet bins bins_shape bins_ranked prepare_card)
open scoped Classical

abbrev Emitter := ℕ × Tape → Packet

def Compiles (emit : Emitter) : Prop :=
  ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
    {t : Term V K} {E : V → V → Bool},
    t.Presents true (fun x y => E x y = true) → Irredundant t →
    ∀ d : V → ℕ, (∀ x y, E x y = true → d x < d y) →
    ∀ (k : ℕ) (c : K → ℕ), Function.Injective c → (∀ i, c i < k) →
      let p := emit (k,anonymous c t)
      p.1 = Fintype.card V ∧ (bins p).map Binary.value =
        (List.range (Fintype.card V+1)).map fun j =>
          (Finset.univ.filter fun S => Feasible E S ∧ cardRel S = j).card

def reduced (emit : Emitter) : Solver := fun q => bins (emit (Shadows.normalize q))

theorem bins_unique {p q : Packet} (n : p.1 = q.1)
    (h : (bins p).map Binary.value = (bins q).map Binary.value) : bins p = bins q := by
  obtain ⟨lp,wp⟩ := bins_shape p
  obtain ⟨lq,wq⟩ := bins_shape q
  apply List.ext_getElem
  · rw [lp,lq,n]
  intro i hi hj
  apply Packed.same_word
  · rw [wp _ (List.getElem_mem hi),wq _ (List.getElem_mem hj),n]
  · have a : i < ((bins p).map Binary.value).length := by rw [List.length_map]; exact hi
    have b : i < ((bins q).map Binary.value).length := by rw [List.length_map]; exact hj
    have eq : ((bins p).map Binary.value).getD i 0 = ((bins q).map Binary.value).getD i 0 :=
      congrArg (fun l : List ℕ => l.getD i 0) h
    rw [getD_of_lt 0 a,getD_of_lt 0 b,List.getElem_map,List.getElem_map] at eq
    exact eq

variable {emit : Emitter} {M : CostModel} {g : ℕ → ℕ}

theorem reduced_correct (h : Compiles emit) : Correct (reduced emit) := by
  intro V K _ _ _ t E pres d hd k c inj lim
  obtain ⟨same,fresh⟩ := clean_correct pres
  obtain ⟨size,vals⟩ := h same fresh d hd k c inj lim
  rw [reduced,Shadows.normalize_eq inj lim]
  exact bins_unique (size.trans (prepare_card t).symm)
    (vals.trans (bins_ranked pres d hd).symm)

theorem reduced_time (p : Within M (charge g) emit) : Within M (charge g) (reduced emit) :=
  (Within.pre (r := fun q : ℕ × Tape => g q.1) Shadows.pts_normalize p
    (fun q => g q.1) (fun _ => rfl)).post Extrema.Program.pts_bins

theorem index_bounds (p : Within M (charge g) emit) :
    Within M (fun q : Input => csize q + g (q.1.1+2)) (counts (reduced emit)) ∧
    Within M (querySize g) (walk (reduced emit)) ∧
    Within M (fun q : PosetCode × Source × Binary.Word => csize q + g (q.2.1.1+2))
      (optimal (reduced emit)) :=
  ⟨counts_time (reduced_time p),walk_time (reduced_time p),optimal_time (reduced_time p)⟩

end HasseJump.Clique.Slots.Syntax
