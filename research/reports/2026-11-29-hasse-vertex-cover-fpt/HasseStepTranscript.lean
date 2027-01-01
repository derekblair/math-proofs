import HasseStepLog

/-! The log may be consumed online. Folding it after the fact must
give the very same answer for every choice of accumulator type. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K] {P : Program K L}
variable {xs : List (Edge K L)} {c d : Config K L}

theorem Linked.fold (links : Linked P c xs d) (f : Watch K L A) (a : A) :
    (pulse P f)^[xs.length] (a, some c) =
      (xs.foldl (fun b e => f b e.1 e.2) a, some d) := by
  induction xs generalizing c a with
  | nil =>
    change c = d at links
    subst c
    rfl
  | cons e es ih =>
    obtain ⟨src, step, tail⟩ := links
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.foldl_cons, src, pulse, step]
    exact ih (c := e.2) (a := f a c e.2) tail

variable {i : Option L} {v : Cells K} {t : Store K} {n : ℕ}

def transcript (P : Program K L) (i : Option L) (v : Cells K) (ok : Stops P i v) :=
  (walk P (meter recordEdge) (0, []) i v ok).1.2.reverse

theorem transcript_spec (tr : Trace P i (store v) none t n) :
    let es := transcript P i v ⟨n, t, tr⟩
    Linked P (cfg i (store v)) es (cfg none t) ∧ es.length = n := by
  obtain ⟨es, links, len, emitted⟩ := scan_log tr v rfl
  have log : transcript P i v ⟨n, t, tr⟩ = es := by
    unfold transcript
    rw [walk_meter tr]
    change (walk P recordEdge [] i v ⟨n, t, tr⟩).1.reverse = es
    rw [walk_scan tr, emitted, List.append_nil, List.reverse_reverse]
  rw [log]
  exact ⟨links, len⟩

theorem transcript_fold (tr : Trace P i (store v) none t n) (f : Watch K L A) (a : A) :
    (transcript P i v ⟨n, t, tr⟩).foldl (fun b e => f b e.1 e.2) a =
      (walk P (meter f) (0, a) i v ⟨n, t, tr⟩).1.2 := by
  obtain ⟨links, len⟩ := transcript_spec tr
  have folded := links.fold f a
  rw [len, (metered_steps tr f a).2.2.2] at folded
  exact congrArg Prod.fst folded.symm

/-- The cells at an internal restart may have a different sparse
ordering. The suffix of the chronological log is nevertheless exact. -/
theorem transcript_split {j : Option L} {m : ℕ} {w : Cells K}
    (front : Trace P i (store v) j (store w) m)
    (tail : Trace P j (store w) none t n) :
    ∃ pre : List (Edge K L), pre.length = m ∧ Linked P (cfg i (store v)) pre (cfg j (store w)) ∧
      transcript P i v ⟨n+m, t, front.append tail⟩ =
        pre ++ transcript P j w ⟨n, t, tail⟩ := by
  obtain ⟨pre, links, len, _⟩ := scan_log front v rfl
  have back := (transcript_spec tail).1
  have whole := (transcript_spec (front.append tail)).1
  exact ⟨pre, len, links, (whole.unique (links.append back) rfl rfl).1⟩

end HasseCounting.Stack.Replay
