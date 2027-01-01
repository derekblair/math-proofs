import HasseStepSuffix

/-! A compiled TM2 step on the exposed prefixes. One invocation can
serve a whole band, since every cell of the band has the same label
and addressed action path. Only the untouched suffixes vary. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L : Type} [DecidableEq K] {s t : Store K} {pc : Option L}
  {P : Program K L} {l : L} {ds : Path K}

def frontStep (P : Program K L) (l : L) (ds : Path K) : Config K L :=
  (Turing.TM2.step (fun i => compile (P i)) (cfg (some l) (front ds))).getD
    (cfg none (fun _ => []))

theorem frontStep_eq (P : Program K L) (l : L) (ds : Path K) :
    frontStep P l ds =
      cfg (execute (P l) (front ds)).1 (execute (P l) (front ds)).2 := by
  change Turing.TM2.stepAux (compile (P l)) none (front ds) = _
  exact compile_exact _ _ _

def suffixes (s : Store K) (ds : Path K) : Store K :=
  fun k => (s k).drop (front ds k).length

theorem Effect.compiled (h : Effect (P l) s t pc ds) :
    let r := frontStep P l ds
    r.l = pc ∧ actions (P l) (front ds) = ds ∧
      SplitAt s (front ds) (suffixes s ds) ∧ SplitAt t r.stk (suffixes s ds) := by
  have enough : Covers s ds := by rw [← h.2]; exact covers_actions _ _
  have split : SplitAt s (front ds) (suffixes s ds) := by
    intro k
    obtain ⟨tail,e⟩ := enough k
    rw [suffixes,e,List.drop_left' (show (front ds k).length = (front ds k).length from rfl)]
  have short : Covers (front ds) (actions (P l) s) := by
    rw [h.2]
    exact fun k => ⟨[],(List.append_nil _).symm⟩
  obtain ⟨acts,next,out⟩ := execute_front (P l) split short
  rw [h.1] at next out
  rw [frontStep_eq]
  exact ⟨next,acts.trans h.2,split,out⟩

/-- Both file endpoints and every intermediate configuration are
covered. Each column uses the same compiled result with its own tail. -/
theorem Frames.compiled {n : ℕ} (h : Frames (P l) s t pc ds n) (pos : 0 < n) :
    let r := frontStep P l ds
    r.l = pc ∧ actions (P l) (front ds) = ds ∧
    ∃ row : ℕ → Store K, row 0 = s ∧ row n = t ∧ ∀ j < n,
      SplitAt (row j) (front ds) (suffixes (row j) ds) ∧
      SplitAt (row (j+1)) r.stk (suffixes (row j) ds) ∧
      Turing.TM2.step (fun i => compile (P i)) (cfg (some l) (row j)) =
        some (cfg pc (row (j+1))) := by
  obtain ⟨row,a,b,f⟩ := h
  have first := (f 0 pos).compiled (P := P) (l := l)
  refine ⟨first.1,first.2.1,row,a,b,?_⟩
  intro j lt
  have e := f j lt
  have both := e.compiled (P := P) (l := l)
  refine ⟨both.2.2.1,both.2.2.2,?_⟩
  change some (Turing.TM2.stepAux (compile (P l)) none (row j)) = _
  rw [compile_exact,e.1]

end HasseCounting.Stack.Replay.Batch
