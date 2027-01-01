import HasseFlowHistory
import HasseOrderComparison

/-! Recover the indices and incoming accumulator values at all successful
trials, keeping the actual compiled sites of both consumers. -/
namespace HasseCounting.Stack.Loop
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def indices (I : Input) := (List.range (rounds I)).filter (valid I)

/-- Sum of the contributions strictly before the current trial. -/
noncomputable def subtotal (I : Input) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if valid I i then Ctrl.fixedNat (pick (Exec.core I) (tuple I i)) else 0

variable {K L M : Type} [DecidableEq K] {r : Reg → K} {p q : Flow K}
variable {P : Program K L} {Q : Program K M} {H : History P Q}

theorem track_trial (a : Site P (trial r p)) (b : Site Q (trial r q))
    (hr : Function.Injective r) {I : Input} {j : ℕ} {s t : Store K}
    (hs : Ready r I (tuple I j) s) (ht : t (r .Bad) = [])
    (yes : valid I j = true → Tracks H a.right.left.yes b.right.left.yes s t ([j]))
    (no : valid I j ≠ true → t = s) :
    Tracks H a b s t (if valid I j then [j] else []) := by
  by_cases hv : valid I j = true
  · rw [ite_eq_left hv]
    obtain ⟨_, pre⟩ := trialScan_runs hr hs
    have empty : s (r .Bad) = [] := hs.empty _ (by decide)
    have clean : s[r .Bad ↦ []] = s := by rw [← empty]; simp
    rw [(valid_iff I j).mp hv, unary_zero, clean] at pre
    have test : execute (emptyCode (r .Bad)) s = (some true,s) := by
      simp [emptyCode, execute, empty]
    have post := dropAll_eq (A := r .Bad) [] (s := t) ht
    have restore : t[r .Bad ↦ []] = t := by rw [← ht]; simp
    rw [restore] at post
    exact Tracks.prepend pre (Tracks.append (Tracks.yes test (yes hv)) (post.le le_rfl))
  · rw [ite_eq_right hv]
    have skip := compare_trial (floor := 0) (extra := 0) (p := p) (q := q)
      hr hs ht (fun h => (hv h).elim) no
    obtain ⟨_, _, left, right⟩ := skip
    rw [Nat.mul_zero, Nat.add_zero] at right
    exact Tracks.sameTime left right

theorem track_loop (a : Site P (loopFlow r p)) (b : Site Q (loopFlow r q))
    (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I (tuple I 0) s)
    {Acc : K} (hA : ∀ x, r x ≠ Acc) (f : ℕ → List Bool → List Bool)
    (hk : ∀ j < rounds I, valid I j = true →
      Tracks H a.loopBody.left.right.left.yes.right.left b.loopBody.left.right.left.yes.right.left
        ((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) ([j])) :
    Tracks H a b s (s[Acc ↦ acc I f (s Acc) (rounds I)]) (indices I) := by
  obtain ⟨hG, hG', hGA, hstep, h0, hN⟩ := stage_invariants hr hs hA f
  obtain ⟨U, init, go, decStep, stop⟩ := stage_control hr hG hG'
  have pass (j : ℕ) (hj : j < rounds I) :
      Tracks H a.loopBody b.loopBody (stage r I s Acc f j) (U (j+1))
        (if valid I j then [j] else []) := by
    refine Tracks.append ?_ (decStep j hj)
    apply track_trial (r := r) (p := p) (q := q) a.loopBody.left b.loopBody.left hr (hG' j hj)
    · rw [Function.update_of_ne (hr.ne (by decide : Reg.Bad ≠ Reg.word))]
      exact (hG (j+1)).empty _ (by decide)
    · intro hv
      rw [hstep, acc, ite_eq_left hv]
      obtain ⟨_, _, pre, post⟩ := census_parts hr hv (hG' j hj) hA (f j (acc I f (s Acc) j))
      exact Tracks.prepend pre (Tracks.append (hk j hj hv) (post.le le_rfl))
    · intro hv
      rw [hstep, acc, ite_eq_right hv, ← hGA j]
      exact Function.update_eq_self Acc _
  have run := Tracks.loop_of a b (rounds I) U (stage r I s Acc f) (valid I) go pass stop
  rw [init, h0, hN] at run
  exact run

/-- A consumer only needs to handle the actual partial sum, even if
the input has many rejected trials before the first contribution. -/
theorem track_orders (a : Site P (ordersFlow r p)) (b : Site Q (ordersFlow r q))
    (hr : Function.Injective r) {I : Input} {s t : Store K} (hs : Encoded r I s)
    {Acc : K} (hA : ∀ x, r x ≠ Acc) (W : ℕ) (h0 : s Acc = enc W 0)
    {d : ℕ} (whole : RunsLE (ordersFlow r p) s t d)
    (hk : ∀ j < rounds I, valid I j = true →
      Tracks H a.right.left.loopBody.left.right.left.yes.right.left
        b.right.left.loopBody.left.right.left.yes.right.left
        ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W (subtotal I j)])
        ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)]
          [Acc ↦ enc W (subtotal I j + Ctrl.fixedNat (pick (Exec.core I) (tuple I j)))]) ([j])) :
    Tracks H a b s t (indices I) := by
  let g (j : ℕ) := Ctrl.fixedNat (pick (Exec.core I) (tuple I j))
  have inside := track_loop (r := r) (p := p) (q := q) (H := H) a.right.left b.right.left
    hr (hs.ready hr) hA (Ctrl.addTerm W g) ?_
  · exact Tracks.within inside (front_runs hr hs) whole
  intro j hj hv
  rw [Ctrl.stage_store r I s Acc hA (Ctrl.addTerm W g) j (ulist (roundCensus I j)),
    Ctrl.start_other r I s Acc hA, h0, Ctrl.acc_enc, Ctrl.addTerm_enc]
  simp only [Function.update_idem]
  exact hk j hj hv

end HasseCounting.Stack.Loop
