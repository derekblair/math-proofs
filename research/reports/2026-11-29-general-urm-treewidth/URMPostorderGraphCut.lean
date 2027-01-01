import URMPostorderGraphAugment

/-!
Bit search on an ordered list of split arcs. One clock of node width
and the unary residual budget suffice. Only the proof counts arcs,
searches and transition budgets. Run until the terminal control mode.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open URMSeparator VertexCut Node
open Links (Tape node flat)
variable {p r M : Nat} {es : List Edge}

def beginRound (p : Nat) (es : List Edge) (r : Nat) : Code :=
  .round (flat p es) (node p source) (node p sink) r

def finish (p : Nat) (z : Option (List Node)) : Code :=
  .done z.isSome (words p (z.getD []))

def post (p : Nat) (es : List Edge) (z : Option (List Node)) :=
  ∀ xs, z = some xs → OK p xs ∧ xs.length ≤ es.length+1

def bill (M : Nat) :=
  (M+1)*allowance M + M*(2*M*11+11) + 20*M+40

def time (p M r : Nat) := (r+1)*bill M*Port.cost (p+2)

def after (p : Nat) (es : List Edge) (r : Nat) (hit : Bool) (rest xs hist sink : Tape) :=
  clear rest <|
    if !hit then clear (flat p es) <| clear hist <| clear (node p source) <| clear sink <|
      .drain r xs
    else clear xs <|
      match r with
      | 0 => clear (flat p es) <| clear hist <| clear (node p source) <| clear sink <|
          .done false []
      | n+1 =>
        dup sink [] fun sink target =>
        .back target hist [] fun root path =>
        clear root <| .push (flat p es) path fun rs => .round rs (node p source) sink n

theorem roundStart (h : Valid p es) (r : Nat) :
    Ticks p (beginRound p es r) ((es.length+1)*allowance es.length + 2*es.length+4)
      (issue p (run es) (after p es r)) := by
  have a : OK p [source] := addNode (source_ok _) (by simp [OK])
  have d := discovery (hist := []) (M := es.length) h a rfl (Nat.le_refl _) (by simp)
    (after p es r)
  rw [cons,show words p [] = [] from rfl,List.append_nil] at d
  refine Ticks.le (Ticks.seq (go rfl) (Ticks.seq (copy (flat p es) [] _
    (flatLen _ (Nat.le_refl _))) (Ticks.seq (double source [] _) (n := (es.length+1)*allowance es.length) ?_))) (by omega)
  simp only [List.append_nil]
  exact d

/-- Erase the unused allowance even when no augmentation was possible. -/
theorem drain (r : Nat) (xs : Tape) :
    Run step (.ready (p+2) (.drain r xs)) (r+1) (.ready (p+2) (.done true xs)) := by
  induction r with
  | zero => exact .one rfl
  | succ r ih => exact .next rfl ih

private theorem drained (r : Nat) (xs : Tape) :
    Ticks p (.drain r xs) (r+1) (.done true xs) :=
  ⟨r+1,Nat.le_mul_of_pos_right _ (by unfold Port.cost; omega),drain r _⟩

private theorem successBound {a b r : Nat} (h : 0 < b) (l : a ≤ b+r) : a ≤ (r+1)*b := by
  have := Nat.le_mul_of_pos_right r (show 0 < b by omega)
  rw [Nat.succ_mul]
  omega

theorem complete (h : Valid p es) (r : Nat) :
    let z := Flow.decideCut es source sink r
    Ticks p (beginRound p es r) ((r+1)*bill es.length) (finish p z) ∧ post p es z := by
  induction r generalizing es with
  | _ =>
    have g := run_good h
    have a := roundStart h
    have e := (run_eq es).symm
    have out := Flow.augment_spec es source sink
    rw [e] at out
    dsimp only
    rw [Flow.decideCut,e]
    generalize hx : run es = state at g a out ⊢
    obtain ⟨hit,todo,xs,hist⟩ := state
    dsimp only [Good] at g
    obtain ⟨vt,vx,vh,lt,lx,lh⟩ := g
    have startLen := Nat.le_refl es.length
    cases hit
    case false =>
      refine ⟨?_,fun ys he => ?_⟩
      · refine Ticks.le (Ticks.seq (a _) (Ticks.seq (removeArcs _ _ lt)
          (Ticks.seq (removeArcs _ _ startLen) (Ticks.seq (removeArcs _ _ lh)
          (Ticks.seq (forget source _) (Ticks.seq (forget sink _) (drained _ _))))))) ?_
        apply successBound (by unfold bill; omega)
        unfold bill
        omega
      · cases Option.some.inj he
        exact ⟨vx,lx⟩
    case true =>
      first
      | refine ⟨?_,fun ys he => nomatch he⟩
        refine Ticks.le (Ticks.seq (a 0) (Ticks.seq (removeArcs _ _ lt)
          (Ticks.seq (removeWords _ _ lx) (Ticks.seq (removeArcs _ _ startLen)
          (Ticks.seq (removeArcs _ _ lh) (Ticks.seq (forget source _) (forget sink _))))))) ?_
        rw [Nat.one_mul]; unfold bill; omega
      | rename_i n ih
        have sz : (table es hist sink).length = es.length :=
          (show Flow.Push es source sink (table es hist sink) from out).size
        obtain ⟨fit,plen⟩ := path_spec vh sink
        have vp := h.replay fit
        obtain ⟨t,le⟩ := ih (es := table es hist sink) vp
        rw [sz] at t
        refine ⟨?_,?_⟩
        · let replay := (path hist sink).length*(2*es.length*11+11)+1
          let rest := replay + (n+1)*bill es.length
          refine Ticks.le (Ticks.seq (a (n+1)) (Ticks.seq (removeArcs _ _ lt)
            (Ticks.seq (removeWords _ _ lx) (Ticks.seq (double sink [] _) (n := 9*hist.length+1+(2+rest)) ?_)))) ?_
          · simp only [List.append_nil]
            refine Ticks.seq (backtrack vh sink (sink_ok _) [] _) (n := 2+rest) ?_
            rw [List.append_nil]
            refine Ticks.seq (forget _ _) (n := rest) ?_
            exact Ticks.seq (pushPath (M := 2*es.length) h fit (by omega) _) t
          · have le' := Nat.mul_le_mul_right (2*es.length*11+11) (Nat.le_trans plen lh)
            rw [Nat.succ_mul _ (bill es.length)]
            unfold rest replay bill
            omega
        · intro ys he
          have l := le ys he
          rw [sz] at l
          exact l

def initial (p r : Nat) (bits src dst : Tape) :=
  Port.State.ready (p+2) (Code.round bits src dst r)

def final (p : Nat) (z : Option (List Node)) :=
  Port.State.ready (p+2) (finish p z)

theorem halt (p : Nat) (z : Option (List Node)) : step (final p z) = none := rfl

theorem pass (h : Valid p es) (r : Nat) :
    ∃ m ≤ time p es.length r,
      Run step (initial p r (flat p es) (node p source) (node p sink)) m
        (final p (Flow.decideCut es source sink r)) :=
  (complete h r).1

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.roundStart
#print axioms URMBitRun.Graph.Residual.drain
#print axioms URMBitRun.Graph.Residual.complete
#print axioms URMBitRun.Graph.Residual.halt
#print axioms URMBitRun.Graph.Residual.pass
