import URMTransition
import URMAlignment

namespace URMForestLift.Reduction
variable {E V W U : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    [LinearOrder U] [Fintype E] [Fintype V] (p : E → V × V) (w : E → W)
    (a : E → Prop) [DecidablePred a]

/-- Even the tie decisions are unchanged, since the Boolean comparator
passed to merge sort is the same function on live occurrences. -/
theorem accepted_map (f : W → U) (mono : StrictMono f) :
    accepted p (f ∘ w) a = accepted p w a := by
  have eq : (fun i j : Subtype a => decide ((f ∘ w) j.val ≤ (f ∘ w) i.val)) =
      (fun i j : Subtype a => decide (w j.val ≤ w i.val)) := by
    funext i j
    exact decide_eq_decide.mpr mono.le_iff_le
  have same (l : List (Subtype a)) :
      forest (fun j : Subtype a => p j.val) (fun j => (f ∘ w) j.val) l =
      forest (fun j : Subtype a => p j.val) (fun j => w j.val) l :=
    congrArg (fun cmp : Subtype a → Subtype a → Bool =>
      run (fun j : Subtype a => p j.val) (fun _ => false) (l.mergeSort cmp)) eq
  have keep (l : List (Subtype a)) (i : E) :
      masked p (f ∘ w) a l i = masked p w a l i := by
    unfold masked
    by_cases hi : a i
    · rw [dif_pos hi, dif_pos hi]
      exact congrFun (same l) ⟨i,hi⟩
    · rw [dif_neg hi, dif_neg hi]
  ext i
  simp only [accepted, Finset.mem_filter, keep]

variable (X b : Finset V) (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X)

theorem scanTree_map (f : W → U) (mono : StrictMono f) :
    scanTree p (f ∘ w) a X inside = scanTree p w a X inside := by
  unfold scanTree On.toTree
  congr 1
  exact accepted_map p w a f mono

/-- No assumption about the hidden values beyond strict monotonicity.
The input forest, ordered deletion log and output tree are identical. -/
theorem scan_trace_map (f : W → U) (mono : StrictMono f) (hb : b ⊆ X) :
    let c := compress w b (scanTree p w a X inside) hb
    let d := compress (f ∘ w) b (scanTree p (f ∘ w) a X inside) hb
    c.log = d.log ∧ c.tree = d.tree := by
  let c := compress w b (scanTree p w a X inside) hb
  have tr : Trace (f ∘ w) b (scanTree p (f ∘ w) a X inside) c.log c.tree := by
    rw [scanTree_map p w a X inside f mono]
    exact c.trace.mapScores f mono
  exact tr.unique (compress (f ∘ w) b (scanTree p (f ∘ w) a X inside) hb).trace

end URMForestLift.Reduction

namespace URMForestLift.Reduction.Piece

variable {I V : Type} (p : I → V × V) (m : I → Bool) (r : V → ℚ) (f : ℚ ↪o ℚ)

theorem valid_move (A : Set V) (a : Set I) (X B : Set V) (s : I → Prop) :
    Valid p A m (f ∘ r) a X B s ↔ Valid p A m r a X B s := by
  simp only [Valid,Witness,Safe,selected_iff]
  have eq : Fits (scored p m (f ∘ r)) (induced p A a) (X ∩ A) (B ∩ A) ↔
      Fits (scored p m r) (induced p A a) (X ∩ A) (B ∩ A) := by
    constructor
    · intro h
      exact ⟨fun i hi si => f.injective (h.rank i hi si),h.unique,h.cover⟩
    · intro h
      exact ⟨fun i hi si => congrArg f (h.rank i hi si),h.unique,h.cover⟩
  rw [eq]

variable [LinearOrder I] [LinearOrder V] [Fintype I] [Fintype V]
    (a : I → Prop) [DecidablePred a]

theorem accepted_move :
    accepted p (scored p m (f ∘ r)).weight a = accepted p (scored p m r).weight a := by
  rw [move_score]
  exact accepted_map p _ a (move f) (move_strict f)

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.accepted_map
#print axioms URMForestLift.Reduction.scanTree_map
#print axioms URMForestLift.Reduction.scan_trace_map
#print axioms URMForestLift.Reduction.Piece.valid_move
#print axioms URMForestLift.Reduction.Piece.accepted_move
