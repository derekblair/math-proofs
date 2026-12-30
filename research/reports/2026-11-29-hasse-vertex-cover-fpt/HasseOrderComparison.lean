import HasseFlowComparison
import HasseOrderVisits
import HasseController

/-! Synchronize two consumers of the order loop. Invalid tuples take
the same rejection branch. A valid tuple pays exactly one difference,
regardless of the duration of the census, weighting or cleanup. -/
namespace HasseCounting.Stack.Loop
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 1200000
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

variable {K : Type} [DecidableEq K] {r : Reg → K} {floor extra : ℕ}

/-- The two runs surrounding a consumer, independent of its code. -/
theorem census_parts (hr : Function.Injective r) {I : Input} {j : ℕ} (hv : valid I j = true)
    {s : Store K} (hs : Ready r I (tuple I j) s) {Acc : K}
    (hA : ∀ x, r x ≠ Acc) (v : List Bool) :
    ∃ a b, RunsLE (Census.censusFlow (r ∘ cenReg)) s
        (s[r .census ↦ ulist (roundCensus I j)]) a ∧
      Runs (dropAll (r .census)) ((s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v])
        (s[Acc ↦ v]) b := by
  have hA' : ∀ x, Acc ≠ r x := fun x => (hA x).symm
  have z : s (r .census) = [] := hs.empty _ (by decide)
  have pre := Census.censusFlow_runs (r ∘ cenReg) (hr.comp cenReg_injective) (tuple_lt I j)
    (length_tuple I j) (tuple_nodup hv) hs.census (hs.empty _ (by decide)) z
    (hs.empty _ (by decide))
  change RunsLE _ s (s[r .census ↦ ulist (roundCensus I j)]) _ at pre
  have post := dropAll_eq (A := r .census) (ulist (roundCensus I j))
    (s := (s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v]) (by simp [hA])
  have back : ((s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v])[r .census ↦ []] =
      s[Acc ↦ v] := by
    funext x
    chain_at x [r .census, Acc]
  rw [back] at post
  exact ⟨_, _, pre, post⟩

/-- Put the same census before each consumer and clear it afterwards. -/
theorem compare_body (hr : Function.Injective r) {I : Input} {j : ℕ} (hv : valid I j = true)
    {s : Store K} (hs : Ready r I (tuple I j) s) {p q : Flow K} {Acc : K}
    (hA : ∀ x, r x ≠ Acc) {v : List Bool}
    (hk : Compared floor extra p q (s[r .census ↦ ulist (roundCensus I j)])
      ((s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v]) 1) :
    Compared floor extra (body r p) (body r q) s (s[Acc ↦ v]) 1 := by
  obtain ⟨_, _, pre, post⟩ := census_parts hr hv hs hA v
  exact (hk.append (post.le le_rfl)).prepend pre

def trialScan (r : Reg → K) : Flow K :=
  pairs (r .word) (r .P) (r .P') (r .X) (r .Y) (r .T) (r .X') (r .Y') (r .R) (r .Bad)
    (coreOracle (r .core) (r .X) (r .Y) (r .C') (r .I') (r .T') (r .Rf)
      (r .width) (r .Ra) (r .Rs) (r .table) (r .R))

/-- One trial before the cyclic decrement. -/
def trial (r : Reg → K) (p : Flow K) : Flow K :=
  .seq (trialScan r) (.seq (.test (emptyCode (r .Bad)) (body r p) .nop) (dropAll (r .Bad)))

theorem trialScan_runs (hr : Function.Injective r) {I : Input} {j : ℕ} {s : Store K}
    (hs : Ready r I (tuple I j) s) :
    ∃ n, RunsLE (trialScan r) s
      (s[r .Bad ↦ unary (violations (lessAt (Exec.core I)) List.nil (tuple I j))]) n := by
  have regs : [r .word,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad].Nodup :=
    List.Nodup.map hr (by decide : [Reg.word,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad].Nodup)
  have oracle : [r .core,r .X,r .Y,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table,
      r .R].Nodup :=
    List.Nodup.map hr (by decide : [Reg.core,.X,.Y,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table,
      .R].Nodup)
  have disjoint : ∀ A ∈ [r .word,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad],
      A ∉ [r .core,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table] :=
    map_disjoint hr (l := [.word,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad])
      (m := [.core,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table]) (by decide)
  have pre := pairs_runs regs (coreOracle_spec oracle (Exec.core I)) (oracleOk_steady disjoint)
    (tuple I j) (tuple_lt I j) hs.word (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) hs.oracle
  have empty : s (r .Bad) = [] := hs.empty _ (by decide)
  rw [empty, List.append_nil] at pre
  exact ⟨_, pre⟩

theorem compare_trial (hr : Function.Injective r) {I : Input} {j : ℕ} {s t : Store K}
    (hs : Ready r I (tuple I j) s) (ht : t (r .Bad) = []) {p q : Flow K}
    (yes : valid I j = true → Compared floor extra (body r p) (body r q) s t 1)
    (no : valid I j ≠ true → t = s) :
    Compared floor extra (trial r p) (trial r q) s t (if valid I j then 1 else 0) := by
  obtain ⟨_, pre⟩ := trialScan_runs hr hs
  have empty : s (r .Bad) = [] := hs.empty _ (by decide)
  by_cases hv : valid I j = true
  · rw [ite_eq_left hv]
    have clean : s[r .Bad ↦ []] = s := by rw [← empty]; simp
    rw [(valid_iff I j).mp hv, unary_zero, clean] at pre
    have test : execute (emptyCode (r .Bad)) s = (some true,s) := by
      simp [emptyCode, execute, empty]
    have pass : Compared floor extra
        (.test (emptyCode (r .Bad)) (body r p) .nop)
        (.test (emptyCode (r .Bad)) (body r q) .nop) s t 1 := by
      obtain ⟨a, lo, left, right⟩ := yes hv
      refine ⟨a+1, lo.trans (Nat.le_succ _), .yes test left, ?_⟩
      rw [show a+1+1*extra = a+1*extra+1 by omega]
      exact .yes test right
    have post := dropAll_eq (A := r .Bad) [] (s := t) ht
    have restore : t[r .Bad ↦ []] = t := by rw [← ht]; simp
    rw [restore] at post
    exact (pass.append (post.le le_rfl)).prepend pre
  · rw [ite_eq_right hv, no hv]
    have nz := mt (valid_iff I j).mpr hv
    obtain ⟨v, e⟩ : ∃ v, violations (lessAt (Exec.core I)) List.nil (tuple I j) = v+1 :=
      ⟨_, (Nat.succ_pred_eq_of_ne_zero nz).symm⟩
    rw [e] at pre
    have test : execute (emptyCode (r .Bad)) (s[r .Bad ↦ unary (v+1)]) =
        (some false, s[r .Bad ↦ unary (v+1)]) := by simp [emptyCode, execute, unary_succ]
    have post := dropAll_eq (A := r .Bad) (unary (v+1))
      (s := s[r .Bad ↦ unary (v+1)]) (by simp)
    have restore : (s[r .Bad ↦ unary (v+1)])[r .Bad ↦ []] = s := by rw [← empty]; simp
    rw [restore] at post
    obtain ⟨a, _, first⟩ := pre
    simp only [Compared, Nat.zero_mul, Nat.add_zero]
    refine ⟨_, Nat.zero_le _, first.seq ((Runs.no (p := body r p) test Runs.nop).seq post), ?_⟩
    exact first.seq ((Runs.no (p := body r q) test Runs.nop).seq post)

/-- The tests and decrements around the changing consumer. -/
theorem stage_control_exact (hr : Function.Injective r) {I : Input} {G : ℕ → Store K}
    (hG : ∀ j, Ready r I (if j < rounds I then tuple I j else tuple I 0) (G j))
    (hG' : ∀ j < rounds I, Ready r I (tuple I j) (G j)) :
    ∃ P : ℕ → Store K, P 0 = G 0 ∧
      (∀ i < rounds I, execute (running (r .F)) (P i) = (some true, G i)) ∧
      (∀ i < rounds I, Runs (decrement (r .word) (r .E) (r .bound) (r .T) (r .F))
        ((G (i+1))[r .word ↦ G i (r .word)]) (P (i+1))
        (decrementTicks (Exec.core I).length (tuple I i))) ∧
      execute (running (r .F)) (P (rounds I)) = (some false, G (rounds I)) := by
  have regs : Regs (r .word) (r .E) (r .bound) (r .T) (r .F) := by
    have nd : [r .word, r .E, r .bound, r .T, r .F].Nodup :=
      List.Nodup.map hr (by decide : [Reg.word,.E,.bound,.T,.F].Nodup)
    nodup_ne nd
    constructor <;> assumption
  exact sweep_control_exact regs
    (b := (Exec.core I).length) (m := (Exec.core I).length) (rounds_pos I)
    G
    (fun j hj => (hG' j hj).word)
    (by
      rw [(hG _).word,ite_eq_right (show ¬ (Exec.core I).length^(Exec.core I).length < rounds I
        from lt_irrefl _),tuple,Nat.sub_zero]
      rfl)
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).bound)
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).empty _ (by decide))

theorem stage_control (hr : Function.Injective r) {I : Input} {G : ℕ → Store K}
    (hG : ∀ j, Ready r I (if j < rounds I then tuple I j else tuple I 0) (G j))
    (hG' : ∀ j < rounds I, Ready r I (tuple I j) (G j)) :
    ∃ P : ℕ → Store K, P 0 = G 0 ∧
      (∀ i < rounds I, execute (running (r .F)) (P i) = (some true, G i)) ∧
      (∀ i < rounds I, RunsLE (decrement (r .word) (r .E) (r .bound) (r .T) (r .F))
        ((G (i+1))[r .word ↦ G i (r .word)]) (P (i+1))
        ((Exec.core I).length*(2*(Exec.core I).length+6)+4)) ∧
      execute (running (r .F)) (P (rounds I)) = (some false, G (rounds I)) := by
  obtain ⟨P, init, go, decStep, stop⟩ := stage_control_exact hr hG hG'
  refine ⟨P, init, go, fun i hi => (decStep i hi).le ?_, stop⟩
  simpa only [length_tuple] using decrementTicks_le (Exec.core I).length (tuple I i)

/-- Charge a call exactly on the tuples accepted by the order test. -/
theorem compare_loop (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Ready r I (tuple I 0) s) {p q : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    (f : ℕ → List Bool → List Bool)
    (hk : ∀ j < rounds I, valid I j = true →
      Compared floor extra p q ((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) 1) :
    Compared floor extra (loopFlow r p) (loopFlow r q) s
      (s[Acc ↦ acc I f (s Acc) (rounds I)]) (Exec.candidates I).card := by
  obtain ⟨hG, hG', hGA, hstep, h0, hN⟩ := stage_invariants hr hs hA f
  obtain ⟨P, init, go, decStep, stop⟩ := stage_control hr hG hG'
  let decFlow := decrement (r .word) (r .E) (r .bound) (r .T) (r .F)
  have pass (j : ℕ) (hj : j < rounds I) :
      Compared floor extra (.seq (trial r p) decFlow) (.seq (trial r q) decFlow)
        (stage r I s Acc f j) (P (j+1)) (if valid I j then 1 else 0) := by
    refine Compared.append ?_ (decStep j hj)
    apply compare_trial hr (hG' j hj)
    · rw [Function.update_of_ne (hr.ne (by decide : Reg.Bad ≠ Reg.word))]
      exact (hG (j+1)).empty _ (by decide)
    · intro hv
      rw [hstep, acc, ite_eq_left hv]
      exact compare_body hr hv (hG' j hj) hA (hk j hj hv)
    · intro hv
      rw [hstep, acc, ite_eq_right hv, ← hGA j]
      exact Function.update_eq_self Acc _
  have run := Compared.loop_of (rounds I) P (stage r I s Acc f)
    (fun j => if valid I j then 1 else 0) go pass stop
  change Compared _ _ _ _ (P 0) (stage r I s Acc f (rounds I)) _ at run
  rw [init, h0, hN, visits_eq] at run
  exact run

/-- No need to recompute the costs of cover selection and cleanup.
The bounded run of the first controller supplies both. -/
theorem compare_orders (hr : Function.Injective r) {I : Input} {s t : Store K}
    (hs : Encoded r I s) {p q : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) (W : ℕ)
    (h0 : s Acc = enc W 0) {b : ℕ} (whole : RunsLE (ordersFlow r p) s t b)
    (hk : ∀ j < rounds I, valid I j = true → ∀ x : ℕ,
      Compared floor extra p q
        ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W x])
        ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)]
          [Acc ↦ enc W (x + Ctrl.fixedNat (pick (Exec.core I) (tuple I j)))]) 1) :
    Compared floor extra (ordersFlow r p) (ordersFlow r q) s t (Exec.candidates I).card := by
  let g (j : ℕ) := Ctrl.fixedNat (pick (Exec.core I) (tuple I j))
  unfold ordersFlow at whole ⊢
  have inside := compare_loop (p := p) (q := q) (floor := floor) (extra := extra)
    hr (hs.ready hr) hA (Ctrl.addTerm W g) ?_
  · exact inside.within (front_runs hr hs) whole
  intro j hj hv
  rw [Ctrl.stage_store r I s Acc hA (Ctrl.addTerm W g) j (ulist (roundCensus I j)),
    Ctrl.start_other r I s Acc hA, h0, Ctrl.acc_enc, Ctrl.addTerm_enc]
  simp only [Function.update_idem]
  exact hk j hj hv _

end HasseCounting.Stack.Loop
