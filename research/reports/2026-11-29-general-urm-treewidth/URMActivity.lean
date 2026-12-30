import URMEmptyScan

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMChoice
variable {R : Type} [CommRing R] {b : ℕ} {p : State b × Value R}

theorem intro_active (x : Fin b) (u : State b) (hp : p ∈ introduce x u) (i : Fin b)
    (hi : activity p.1 i = true) : i = x ∨ activity u i = true := by
  simp only [introduce] at hp
  split at hp
  · simp at hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .inr hi
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    change i = x ∨ u.2.2.1 i = true
    simpa only [key_active,Introduce.activate,Bool.or_eq_true,decide_eq_true_eq] using hi

theorem drop_active (x : Fin b) (u : State b) (hp : p ∈ forget x u) :
    activity p.1 = Forget.clear x (activity u) ∧
    ((∀ i, activity p.1 i = false) → p.1.1 = 0 ∧ p.1.2.1 = 0) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have eq : Forget.branch u.2.2 x = some e := of_toList he
  have bits : activity (key e.2.2.1) = Forget.clear x (activity u) :=
    (key_active _).trans (Forget.read _ _ eq).2.active
  refine ⟨bits,?_⟩
  intro off
  have clear : ∀ i, Forget.clear x (activity u) i = false := by rw [← bits]; exact off
  unfold Forget.branch at eq
  split at eq
  · exact RowJoin.empty_scan _ _ _ _ _ _ (z := e) eq clear
  · contradiction

theorem edge_active (X : R) (x y : Fin b) (r a : Bool) (w : ℤ) (u : State b)
    (hp : p ∈ edge X x y r a w u) : activity p.1 = activity u := by
  have each (take : Bool) (delta : ℤ) (z : R)
      (mem : p ∈ (Edge.branch u.2.2 x y take).toList.map (finish delta z)) :
      activity p.1 = activity u := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    have eq : Edge.branch u.2.2 x y take = some e := of_toList he
    exact (key_active _).trans (Edge.read _ _ _ _ eq).2.active
  simp only [edge] at hp
  rcases List.mem_append.mp hp with l|q
  · split at l
    · simp at l
    · exact each false 0 1 l
  · split at q
    · exact each true w (-X) q
    · simp at q

theorem join_active (u v : State b) (hp : p ∈ join u v) :
    activity p.1 = activity u ∧
    ((∀ i, activity p.1 i = false) → p.1.1 = 0 ∧ p.1.2.1 = 0) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,_,hc⟩ := List.mem_filterMap.mp he
  have bits : activity (key e.2.2.1) = activity u :=
    (key_active _).trans (RowJoin.read _ _ c hc).2.active
  refine ⟨bits,?_⟩
  intro off
  have clear : ∀ i, activity u i = false := by rw [← bits]; exact off
  exact RowJoin.empty_scan (z := e) u.2.2.1 (unionCover (decode u.2.2) (decode v.2.2))
    (RowJoin.rank u.2.2 v.2.2 c) (RowJoin.weights u.2.2 v.2.2 c) (RowJoin.ends u.2.2 v.2.2)
    (RowJoin.terminals u.1 v.1 u.2.2.1) hc clear

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

/-- No off-bag slot can become active. At an empty bag the entire
state, including padding and both dimensions, is forced. -/
theorem history_activity (a : Input V) (X : R) (h : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (p : State (t+1) × Value R)
    (hp : p ∈ histories (compile X (schedule a td f))) :
    (∀ i, activity p.1 i = true → ∃ x ∈ td.bag, f x = i) ∧
    (td.bag = ∅ → p.1 = key (initial (t+1))) := by
  induction td generalizing f p with
  | leaf =>
    rw [schedule,compile,histories,List.mem_singleton] at hp
    subst p
    exact ⟨by simp [key_active,initial],fun _ => rfl⟩
  | introV x c ih =>
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    have prev := (ih h.2.2 f u hu).1
    refine ⟨?_,by simp [NiceTD.bag]⟩
    intro i hi
    rcases intro_active _ _ hz i hi with eq|old
    · exact ⟨x,mem_insert_self _ _,eq.symm⟩
    · obtain ⟨y,hy,ey⟩ := prev i old
      exact ⟨y,mem_insert_of_mem hy,ey⟩
  | forgetV x c ih =>
    have good := history_good X (schedule a (.forgetV x c) f) p hp
    simp only [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    let g := restore (c.bag.erase x) f x
    have prev := (ih h.2 g u hu).1
    obtain ⟨bits,small⟩ := drop_active _ _ hz
    have support (i) (hi : activity z.1 i = true) : ∃ y ∈ c.bag.erase x, f y = i := by
      rw [bits] at hi
      have diff : i ≠ g x := by
        intro eq
        subst i
        simp [Forget.clear,g] at hi
      rw [Forget.clear,ite_eq_right diff] at hi
      obtain ⟨y,hy,ey⟩ := prev i hi
      have ne : y ≠ x := fun eq => diff (ey.symm.trans (congrArg g eq))
      exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,(show g y = f y from ite_eq_right ne).symm.trans ey⟩
    refine ⟨support,?_⟩
    intro empty
    change c.bag.erase x = ∅ at empty
    have off (i) : activity z.1 i = false := by
      cases hi : activity z.1 i with
      | false => rfl
      | true =>
        obtain ⟨y,hy,_⟩ := support i hi
        exact (notMem_empty y (empty ▸ hy)).elim
    exact no_slots good off (small off)
  | introE x y c ih =>
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,z,hz,rfl⟩ := split_bind hp
    have prev := (ih h.2.2.2.2 f u hu).1
    have ne : c.bag ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,h.2.1⟩
    refine ⟨?_,fun empty => (ne empty).elim⟩
    change ∀ i, activity z.1 i = true → ∃ x ∈ c.bag, f x = i
    rw [edge_active _ _ _ _ _ _ _ hz]
    exact prev
  | join l r left _ =>
    have good := history_good X (schedule a (.join l r) f) p hp
    rw [schedule,compile,histories] at hp
    obtain ⟨u,hu,y,hy,rfl⟩ := split_bind hp
    obtain ⟨v,hv,z,hz,rfl⟩ := split_bind hy
    have prev := (left h.2.2.2.1 f u hu).1
    obtain ⟨bits,small⟩ := join_active _ _ hz
    have support (i) (hi : activity z.1 i = true) : ∃ x ∈ l.bag, f x = i :=
      prev i ((congrFun bits i).symm.trans hi)
    refine ⟨support,?_⟩
    intro empty
    change l.bag = ∅ at empty
    have off (i) : activity z.1 i = false := by
      cases hi : activity z.1 i with
      | false => rfl
      | true =>
        obtain ⟨x,hx,_⟩ := support i hi
        exact (notMem_empty x (empty ▸ hx)).elim
    exact no_slots good off (small off)

/-- Every surviving history reaches the probed key. In particular,
the root test discards no signed terms, even if the mass vanishes. -/
theorem solve_all (a : Input V) (X : R) (h : td.RootValid G t) :
    let xs := histories (compile X (instructions a t td))
    (solve X (instructions a t td) = none ↔ xs = []) ∧
    ∀ v, solve X (instructions a t td) = some v →
      (∃ p ∈ xs, p.2.1 = v.1) ∧ (∀ p ∈ xs, p.2.1 ≤ v.1) ∧
      v.2 = (xs.map fun p => atWeight p.2 v.1).sum := by
  intro xs
  have endKey (p) (hp : p ∈ xs) : p.1 = key (initial (t+1)) :=
    (history_activity a X h.1 (fun _ => 0) p hp).2 h.2.1
  obtain ⟨empty,present⟩ := solve_spec X (instructions a t td)
  constructor
  · refine empty.trans ?_
    change key (initial (t+1)) ∉ xs.map Prod.fst ↔ xs = []
    constructor
    · intro miss
      cases eq : xs with
      | nil => rfl
      | cons p ps =>
        have hp : p ∈ xs := by simp [eq]
        exact (miss (List.mem_map.mpr ⟨p,hp,endKey p hp⟩)).elim
    · intro eq
      simp [eq]
  · intro v hv
    obtain ⟨⟨p,hp,_,score⟩,bound,mass⟩ := present v hv
    refine ⟨⟨p,hp,score⟩,fun q hq => bound q hq (endKey q hq),mass.trans ?_⟩
    apply congrArg List.sum
    exact List.map_congr_left (fun q hq => ite_eq_left (endKey q hq))

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.intro_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.drop_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.edge_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_activity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_all
