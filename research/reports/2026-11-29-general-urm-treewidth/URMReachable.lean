import URMProgram

-- The preceding module inspected its own declarations. Recheck the
-- exported dependencies from the freshly imported object as well.
run_cmd do
  for decl in #[``URMForestLift.Reduction.Summary.Bits.Program.enumerate,
                ``URMForestLift.Reduction.Summary.Bits.Program.enumeration,
                ``URMForestLift.Reduction.Summary.Bits.Program.solve,
                ``URMForestLift.Reduction.Summary.Bits.Program.solve_spec] do
    let _ ← Lean.getConstInfo decl
    for dep in (← Lean.collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected imported dependency {dep} in {decl}"
  Lean.logInfo "URMProgram imported dependency checks passed"

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice
variable {R : Type} [CommRing R] {b : ℕ} {u v : State b}

def Sound (xs : Rows (State b) R) := ∀ p ∈ xs, Good p.1

theorem sound_collect {xs : Rows (State b) R} (h : Sound xs) : Sound (collect xs) := by
  intro p hp
  have m := (keys_collect p.1 xs).mp (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨q,hq,e⟩ := List.mem_map.mp m
  rw [← e]
  exact h q hq

theorem sound_bind {xs : Rows (State b) R} {g : State b → Rows (State b) R}
    (h : Sound xs) (step : ∀ z, Good z → Sound (g z)) : Sound (bindRows xs g) := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact step x.1 (h x hx) y hy

theorem sound_intro (x : Fin b) (h : Good u) : Sound (R := R) (introduce x u) := by
  intro p hp
  simp only [introduce] at hp
  split at hp
  · simp at hp
  · rcases List.mem_cons.mp hp with rfl|hp
    · exact h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨clean_canonical _ (Introduce.clean _ _ _ h.1),h.2.1,h.2.2.1,canonical_idem _⟩

theorem sound_option (w : ℤ) (f : R) (o : Option (Output.Entry b))
    (ok : ∀ e, o = some e → Output.Proper e) :
    Sound (o.toList.map (finish w f)) := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  apply finish_good w f e
  apply ok e
  cases o <;> simp_all

theorem sound_forget (x : Fin b) (h : Good u) : Sound (R := R) (forget x u) :=
  sound_option _ _ _ (fun _ he => Forget.proper _ _ h.1 he)

theorem sound_edge (X : R) (x y : Fin b) (req allow : Bool) (w : ℤ) (h : Good u) :
    Sound (edge X x y req allow w u) := by
  have each (t : Bool) (a : ℤ) (f : R) :
      Sound ((Edge.branch u.2.2 x y t).toList.map (finish a f)) :=
    sound_option _ _ _ (fun _ he => Edge.proper _ _ _ _ h.1 h.2.1 h.2.2.1 he)
  intro p hp
  simp only [edge] at hp
  rcases List.mem_append.mp hp with left|right
  · split at left
    · simp at left
    · exact each false 0 1 p left
  · split at right
    · exact each true w (-X) p right
    · simp at right

theorem sound_join (hu : Good u) (hv : Good v) : Sound (R := R) (join u v) := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,_,hc⟩ := List.mem_filterMap.mp he
  exact finish_good _ _ e (RowJoin.combine_proper _ _ c hu.1 hv.1 hc)

/-- No validity premise on the instruction tree is needed for these
syntactic invariants. The graph interpretation needs a valid schedule. -/
theorem table_good (X : R) (t : Tree b) : Sound (table (compile X t)) := by
  induction t with
  | empty =>
    rw [compile,table]
    apply sound_collect
    intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact initial_good b
  | add x t ih =>
    rw [compile,table]
    exact sound_collect (sound_bind ih (fun _ h => sound_intro x h))
  | drop x t ih =>
    rw [compile,table]
    exact sound_collect (sound_bind ih (fun _ h => sound_forget x h))
  | edge x y req allow w t ih =>
    rw [compile,table]
    exact sound_collect (sound_bind ih (fun _ h => sound_edge X x y req allow w h))
  | join l r hl hr =>
    rw [compile,table]
    exact sound_collect (sound_bind hl (fun _ h => sound_bind hr (fun _ q => sound_join h q)))

theorem forget_reachable (X : R) (t : Tree b) (p : State b × Value R)
    (hp : p ∈ table (compile X t))
    (x : Fin b) : (Forget.branch p.1.2.2 x).isSome = true ↔
      (p.1.2.2.1 x = true → p.1.2.2.2.1 x = true) :=
  Forget.branch_iff _ _ (table_good X t p hp).1.forest

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_collect
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_bind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_intro
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_option
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_forget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sound_join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.table_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forget_reachable
