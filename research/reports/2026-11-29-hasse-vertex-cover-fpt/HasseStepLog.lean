import HasseStepMeter

/-! Chronological logs of the actual pairs delivered to an observer.
The local condition uses only Mathlib's compiled step and equality of
complete configurations. It has no length, fuel or schedule input. -/
namespace HasseCounting.Stack.Replay

variable {K L : Type}
abbrev Edge (K L : Type) := Config K L × Config K L

def recordEdge : Watch K L (List (Edge K L)) := fun xs c d => (c,d) :: xs

variable [DecidableEq K]

def Linked (P : Program K L) : Config K L → List (Edge K L) → Config K L → Prop
  | c, [], z => c = z
  | c, e :: es, z => e.1 = c ∧
      Turing.TM2.step (fun i => compile (P i)) c = some e.2 ∧ Linked P e.2 es z

variable {P : Program K L} {xs ys : List (Edge K L)} {c d z : Config K L}

theorem Linked.append (h : Linked P c xs d) (k : Linked P d ys z) :
    Linked P c (xs ++ ys) z := by
  induction xs generalizing c with
  | nil =>
    change c = d at h
    exact h.symm ▸ k
  | cons e es ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- No two lists passing the local test can disagree, even about
where the first halt is, or what remains in private storage. -/
theorem Linked.unique (h : Linked P c xs d) (k : Linked P c ys z)
    (hd : d.l = none) (hz : z.l = none) : xs = ys ∧ d = z := by
  have stop (u : Config K L) (hu : u.l = none) :
      Turing.TM2.step (fun i => compile (P i)) u = none := by
    obtain ⟨l, v, s⟩ := u
    change l = none at hu
    subst l
    rfl
  induction xs generalizing c ys with
  | nil =>
    change c = d at h
    subst c
    cases ys with
    | nil => exact ⟨rfl, k⟩
    | cons y ys => exact (Option.noConfusion ((stop d hd).symm.trans k.2.1))
  | cons x xs ih =>
    cases ys with
    | nil =>
      change c = z at k
      subst c
      exact (Option.noConfusion ((stop z hz).symm.trans h.2.1))
    | cons y ys =>
      have eq : x = y := Prod.ext (h.1.trans k.1.symm)
        (Option.some.inj (h.2.1.symm.trans k.2.1))
      subst y
      obtain ⟨same, last⟩ := ih h.2.2 k.2.2
      exact ⟨congrArg (x :: ·) same, last⟩

variable {i j : Option L} {s t : Store K} {n : ℕ}

/-- The reverse accumulator is used only for constant-time insertion. -/
theorem scan_log (tr : Trace P i s j t n) (v : Cells K) (hv : store v = s) :
    ∃ es, Linked P (cfg i s) es (cfg j t) ∧ es.length = n ∧
      ∀ acc, (scan P recordEdge n acc i v).1 = es.reverse ++ acc := by
  induction tr generalizing v with
  | refl => exact ⟨[], rfl, rfl, fun _ => rfl⟩
  | @step i s j t l u n e _ ih =>
    have one : Turing.TM2.step (fun x => compile (P x)) (cfg (some i) s) =
        some (cfg j t) := by
      change some (Turing.TM2.stepAux (compile (P i)) none s) = _
      rw [compile_exact, e]
    rw [← hv, issue_eq] at e
    have pc : (issue (P i) v).1 = j := congrArg Prod.fst e
    have mem : store (issue (P i) v).2 = t := congrArg Prod.snd e
    obtain ⟨es, links, len, acc⟩ := ih _ mem
    refine ⟨(cfg (some i) s, cfg j t) :: es, ⟨rfl, one, links⟩, by rw [List.length_cons, len], ?_⟩
    intro a
    simp only [scan, pc, mem, hv, recordEdge, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact acc _

/-- Locate the outgoing edge after an independently derived prefix.
The live source guarantees that the log has not ended. -/
theorem Linked.at_trace (links : Linked P (cfg i s) xs (cfg none t))
    {u : Store K} (tr : Trace P i s j u n) (live : j ≠ none) :
    ∃ b, xs[n]? = some (cfg j u, b) ∧
      Turing.TM2.step (fun x => compile (P x)) (cfg j u) = some b := by
  induction tr generalizing xs with
  | @refl l w =>
    cases xs with
    | nil =>
      change cfg l w = cfg none t at links
      exact (live (congrArg (fun c => c.l) links)).elim
    | cons x xs =>
      exact ⟨x.2, congrArg some (Prod.ext links.1 rfl), links.2.1⟩
  | @step i s j v m w n e _ ih =>
    cases xs with
    | nil =>
      change cfg (some i) s = cfg none t at links
      cases links
    | cons x xs =>
      have eq : x.2 = cfg j v := by
        have first := links.2.1
        change some (Turing.TM2.stepAux (compile (P i)) none s) = some x.2 at first
        rw [compile_exact, e] at first
        exact (Option.some.inj first).symm
      have rest := links.2.2
      rw [eq] at rest
      rw [List.getElem?_cons_succ]
      apply ih (xs := xs) <;> assumption

end HasseCounting.Stack.Replay
