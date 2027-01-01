import HasseStepProjection
import HasseFlowCheckpoint

/-! A placed subflow can be compressed when every internal source
has the same observation. The step that jumps to the continuation
belongs to the subflow. The standalone halt does not. -/
namespace HasseCounting.Stack.Replay.Projection

variable {K L E A : Type} [DecidableEq K] {p : Flow K} {P : Program K L}

private theorem internal (site : Site P p) (save : Store K → A)
    (keep : ∀ x s, save (execute (P (site.addr x)) s).2 = save s)
    (see : Edge K L → E) (event : A → E)
    (read : ∀ x s j t, save t = save s →
      see (cfg (some (site.addr x)) s, cfg j t) = event (save s))
    {i j : Option (Option p.Lbl)} {s t : Store K} {n : ℕ}
    (tr : Trace (standalone p) i s j t n) (live : j.isSome = true) :
    ∃ es, Linked P (cfg (i.map site.relocate) s) es (cfg (j.map site.relocate) t) ∧
      es.map see = List.replicate n (event (save s)) ∧ save t = save s := by
  induction tr with
  | refl => exact ⟨[], rfl, rfl, rfl⟩
  | @step a s b u l v m e tail ih =>
    cases a with
    | none =>
      have stop : (b,u) = (none,s) := e.symm
      cases stop
      obtain ⟨rfl, _, _⟩ := trace_none tail
      exact (Bool.false_ne_true live).elim
    | some x =>
      have atLabel : P (site.addr x) = (p.code some none x).mount (fun k => k) site.relocate :=
        (site.placed x).trans (p.map_code some none site.relocate x).symm
      change execute (p.code some none x) s = (b,u) at e
      have step : execute (P (site.addr x)) s = (b.map site.relocate,u) := by
        rw [atLabel, execute_relabel, e]
      have saved := keep x s
      rw [step] at saved
      change save u = save s at saved
      have one : Turing.TM2.step (fun i => compile (P i)) (cfg (some (site.addr x)) s) =
          some (cfg (b.map site.relocate) u) := by
        change some (Turing.TM2.stepAux (compile (P (site.addr x))) none s) = _
        rw [compile_exact, step]
      obtain ⟨es, links, eq, last⟩ := ih live
      refine ⟨(cfg (some (site.addr x)) s, cfg (b.map site.relocate) u) :: es,
        ⟨rfl, one, links⟩, ?_, last.trans saved⟩
      rw [List.map_cons, read _ _ _ _ saved, eq, saved, List.replicate_succ]

theorem of_site (site : Site P p) (save : Store K → A)
    (keep : ∀ x s, save (execute (P (site.addr x)) s).2 = save s)
    (see : Edge K L → E) (event : A → E)
    (read : ∀ x s j t, save t = save s →
      see (cfg (some (site.addr x)) s, cfg j t) = event (save s))
    {s t : Store K} {n : ℕ} (run : Runs p s t n) :
    Represents P see (cfg (some site.beginAt) s) [(n, event (save s))]
      (cfg (some site.next) t) ∧ save t = save s := by
  have placed : Placed (standalone p) p some none := fun _ => rfl
  obtain ⟨es, links, eq, keepAll⟩ := internal site save keep see event read (run.trace placed) rfl
  rw [Option.map_some, Flow.map_entry p some none site.relocate] at links
  refine ⟨⟨es, links, ?_⟩, keepAll⟩
  simpa only [decode, List.flatMap_cons, List.flatMap_nil, List.append_nil] using eq

end HasseCounting.Stack.Replay.Projection
