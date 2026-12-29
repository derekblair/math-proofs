import HasseColumnActions
import HasseRouteWords

/-! Transport the *ordered* instruction words of a routine through
a stack renaming and an assignment of labels. The endpoint must
still be live, so the routine's standalone halt is never copied. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K J S E L : Type} [DecidableEq K] [DecidableEq J]

private theorem live_source {P : Program K L} {i : Option L} {j : L}
    {s t : Store K} {es : List (Edge K L)}
    (h : Linked P (cfg i s) es (cfg (some j) t)) : i ≠ none := by
  rintro rfl
  cases es with
  | nil =>
    change cfg none s = cfg (some j) t at h
    cases h
  | cons e es =>
    have bad : none = some e.2 := h.2.1
    contradiction

theorem Follows.mount {P : Program J L} {ρ : Rename K J} {r : Routine K S E}
    {ι : S → L} {ε : E → L} (site : Mounted P ρ r ι ε) (rest : Store J)
    {i j : S ⊕ E} {s t : Store K} {zs : List ℕ}
    (path : Follows r.prog (some i) s (some j) t zs) :
    Follows P (some (Sum.elim ι ε i)) (ρ.embed rest s)
      (some (Sum.elim ι ε j)) (ρ.embed rest t) zs := by
  obtain ⟨es,links,rfl⟩ := path
  induction es generalizing i s with
  | nil =>
    change cfg (some i) s = cfg (some j) t at links
    have pc : i = j := Option.some.inj (congrArg (fun c => c.l) links)
    have mem : s = t := congrArg (fun c => c.stk) links
    subst i
    subst s
    exact .nil
  | cons e es ih =>
    have head := links.2.1
    have tail := links.2.2
    change some (Turing.TM2.stepAux (compile (r.prog i)) none s) = some e.2 at head
    rw [compile_exact] at head
    generalize step : execute (r.prog i) s = out at head
    obtain ⟨pc,v⟩ := out
    rw [← Option.some.inj head] at tail
    change Linked r.prog (cfg pc v) es (cfg (some j) t) at tail
    cases pc with
    | none => exact (live_source tail rfl).elim
    | some y =>
      cases i with
      | inr x =>
        have bad : (none,s) = (some y,v) := step
        cases bad
      | inl x =>
        change execute (r x) s = (some y,v) at step
        rw [List.map_cons]
        refine Columns.beforeRest ?_ ?_ (ih (i := y) (s := v) tail)
        · change execute (P (ι x)) _ = _
          rw [site x,execute_mount,step] <;> rfl
        · change stamp (P (ι x)) _ = _
          rw [site x,Packed.mount_stamp,edgeStamp,links.1] <;> rfl

end HasseCounting.Stack.Replay.Batch
