import MathProofs.HasseJump.PairProjectionRows

/-! # Untagged questions and replies with a charged decoder

The decoder can rebuild the original tags from the source input.
The cost bound charges this second preparation as well as the run
that produced the actual query list.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param PairProjection
open CountingEncode (word)
open CountingPosition (charge)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def ordinary (x : P.base.I) := questions (r.envelopes x)

def PlainCost : Prop :=
  ∃ (read : P.base.I × Words → List ℕ) (t : P.base.I → ℕ) (u : P.base.I × Words → ℕ),
    (∀ x, read (x,replies (r.ordinary x)) = word (P.value x)) ∧
    M.Runs r.ordinary t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,replies (r.ordinary x)) +
      csize (r.ordinary x) + csize (replies (r.ordinary x)) + csize (word (P.value x))

theorem plain_cost (h : r.StarCost) : r.PlainCost := by
  obtain ⟨read,t,u,correct,make,decode,cost⟩ := h
  obtain ⟨⟨v,emit,time⟩,size⟩ := pts_questions (M := M)
  obtain ⟨⟨w,tag,work⟩,_⟩ := pts_restore (M := M)
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Words)
  obtain ⟨b,second⟩ := M.snd (α := P.base.I) (β := Words)
  have fixed (c : ℕ) : FPTBound P.base (fun _ => c) := ⟨fun _ => c,0,fun _ => by simp⟩
  have prep : FPTBound P.base (fun x => csize (r.envelopes x)) := by
    obtain ⟨g,d,lim⟩ := cost
    refine ⟨g,d,fun x => ?_⟩
    have := lim x
    dsimp only at this ⊢
    omega
  have input : FPTBound P.base fun x => csize (r.envelopes x,replies (r.ordinary x)) := by
    obtain ⟨g,d,lim⟩ := sum_time cost (fixed 1)
    refine ⟨g,d,fun x => ?_⟩
    have small : csize (replies (r.ordinary x)) ≤ csize ((r.envelopes x).map receive) :=
      replies_size _
    dsimp only
    rw [csize_prod]
    have := lim x
    dsimp only at this
    omega
  have external := charge (B := P.base) r.envelopes (time.add size) prep
  have localTime := charge (B := P.base) (fun x => (r.envelopes x,replies (r.ordinary x))) work input
  obtain ⟨g,d,lim⟩ := sum_time (sum_time (sum_time cost cost) external)
    (sum_time localTime (fixed (a+a+b)))
  let finish := fun z : P.base.I × Words => read (z.1,restore (r.envelopes z.1,z.2))
  have run := M.comp (M.pair first (M.comp (M.pair (M.comp first make) second) tag)) decode
  have sendAll := M.comp make emit
  refine ⟨finish,_,_,?_,sendAll,run,g,d,fun x => ?_⟩
  · intro x
    change read (x,restore (r.envelopes x,replies (questions (r.envelopes x)))) = _
    rw [restore_eq]
    exact correct x
  · apply le_trans _ (lim x)
    let es := r.envelopes x
    let ys := replies (questions es)
    have small : csize ys ≤ csize (es.map receive) := replies_size es
    have eq : restore (es,ys) = es.map receive := restore_eq es
    let old := t x + u (x,es.map receive) + csize es + csize (es.map receive) +
      csize (word (P.value x))
    change t x + v es + (a + (a + t x + b + w (es,ys)) + u (x,restore (es,ys))) +
      csize (questions es) + csize ys + csize (word (P.value x)) ≤
      old + old + (v es + csize (questions es)) + (w (es,ys) + (a+a+b))
    unfold old
    rw [eq]
    omega

theorem ordinary_parameters (h : r.Doubled) (x : P.base.I) :
    (r.ordinary x).length ≤ r.bound (P.base.param x) ∧
    ∀ q ∈ r.ordinary x, stars.param q ≤ (r.bound (P.base.param x))^2+1 := by
  obtain ⟨len,bounds⟩ := r.star_parameters h x
  refine ⟨?_,fun q m => ?_⟩
  · rw [ordinary,questions,List.length_map]
    exact len
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    exact (bounds e he).1

end HasseJump.WeightedCNF.JumpReduction
