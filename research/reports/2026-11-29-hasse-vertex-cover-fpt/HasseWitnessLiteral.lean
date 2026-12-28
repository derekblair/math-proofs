import HasseWitnessExact

/-! At full resolution the evidence is just a list of natural numbers.
A single pass accepts exactly one such list. It includes every stack
action, even when the net change to the stack is zero. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Actions
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def codes (es : List PairedEdge) := es.map (edgeStamp pairedCode)

private theorem literal_from (I : Input) (y : List Bool)
    {pc : PC} {v : Replay.Cells Bus} {es : List PairedEdge}
    (links : Replay.Linked pairedCode (cfg pc (Replay.store v)) es (cfg none (slots [] [] [] y)))
    (zs : List ℕ) :
    checkFrom I y (zs.map Item.one) pc v = true ↔ zs = codes es := by
  induction es generalizing pc v zs with
  | nil =>
    change cfg pc (Replay.store v) = cfg none (slots [] [] [] y) at links
    have halt : pc = none := congrArg (fun c => c.l) links
    have mem : Replay.store v = slots [] [] [] y := congrArg (fun c => c.stk) links
    subst pc
    cases zs with
    | nil => exact iff_of_true ((Replay.accepts_iff (0,(none : PC),v) y).mpr ⟨rfl, mem⟩) rfl
    | cons => exact iff_of_false Bool.false_ne_true (by simp [codes])
  | cons e es ih =>
    obtain ⟨src, step, more⟩ := links
    cases pc with
    | none => cases step
    | some l =>
      let u := Replay.issue (pairedCode l) v
      have dst : e.2 = cfg u.1 (Replay.store u.2) :=
        Option.some.inj (step.symm.trans (issue_step l v))
      rw [dst] at more
      have head : edgeStamp pairedCode e = stamp (pairedCode l) (Replay.store v) := by
        rw [edgeStamp, src] <;> rfl
      cases zs with
      | nil => simp [checkFrom, Replay.accepts_iff, codes]
      | cons z zs =>
        simp only [List.map_cons, checkFrom, Bool.and_eq_true, beq_iff_eq]
        rw [ih (pc := u.1) (v := u.2) (zs := zs) more]
        change (_ ∧ _) ↔ z :: zs = edgeStamp pairedCode e :: codes es
        rw [List.cons.injEq, head]

def allCodes (I : Input) : List ℕ := codes (pairedLog I)

/-- Feed action words alone, including for all private steps. There
is no phase test, price or convolution in this branch of the checker. -/
theorem literal_iff (I : Input) (y : List Bool) (zs : List ℕ) :
    validate I y (zs.map Item.one) = true ↔ y = encodeCount (count I) ∧ zs = allCodes I := by
  have links := (paired_log I).1
  rw [← Replay.initial_eq (K := Private)] at links
  have exact_list := literal_from I _ links zs
  constructor
  · intro ok
    have out := (validate_exact ok).1
    rw [out] at ok
    exact ⟨out, exact_list.mp ok⟩
  · rintro ⟨rfl, same⟩
    exact exact_list.mpr same

def capture : PairedWatch (List ℕ) :=
  fun acc c d => edgeStamp pairedCode (c,d) :: acc

theorem capture_all (I : Input) :
    (walkPaired I capture []).1.2.reverse = allCodes I ∧
      (allCodes I).length = pairedTicks I := by
  have fold (es : List PairedEdge) (acc : List ℕ) :
      es.foldl (fun b e => capture b e.1 e.2) acc = (codes es).reverse ++ acc := by
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons, ih]
      simp only [codes, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, capture]
  rw [← paired_log_fold, fold, List.append_nil, List.reverse_reverse]
  exact ⟨rfl, by rw [allCodes, codes, List.length_map, (paired_log I).2]⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
