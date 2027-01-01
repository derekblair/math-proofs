import URMHistorySize

/-!
The score projection of the numbered recurrence. The local lists retain
their order and multiplicity when the coefficient ring changes. At a
tie the key and score survive even if neither coefficient survives.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Scores
open URMChoice
variable {A : Type} [CommRing A] {b n m : ℕ}

def project (x : State b × Value A) := (x.1,x.2.1)

theorem intro_project (i : Fin b) (u : State b) :
    (introduce (R := ℤ) i u).map project = (introduce (R := A) i u).map project := by
  simp only [introduce]
  split <;> simp only [List.map_nil,List.map_cons,List.map_map,Function.comp_def,project]

theorem forget_project (i : Fin b) (u : State b) :
    (forget (R := ℤ) i u).map project = (forget (R := A) i u).map project := by
  simp only [forget,List.map_map,Function.comp_def,project,finish]

theorem edge_project (X : A) (i j : Fin b) (r a : Bool) (w : ℤ) (u : State b) :
    (edge (1 : ℤ) i j r a w u).map project = (edge X i j r a w u).map project := by
  cases r <;> cases a <;>
    simp only [edge,ite_true,Bool.false_eq_true,ite_false,List.map_nil,List.map_append,List.map_map,
      Function.comp_def,project,finish]

theorem join_project (u v : State b) :
    (join (R := ℤ) u v).map project = (join (R := A) u v).map project := by
  simp only [join,List.map_map,Function.comp_def,project,finish]

def Safe (n : ℕ) (xs : Rows (State b) A) :=
  ∀ x ∈ xs, Good x.1 ∧ x.2.1.natAbs ≤ n

omit [CommRing A] in
theorem Safe.tail {x : State b × Value A} {xs} (h : Safe n (x::xs)) :
    Safe n xs := fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Safe.insert {k : State b} {v : Value A} {xs}
    (hk : Good k) (hv : v.1.natAbs ≤ n) (hs : Safe n xs) :
    Safe n (put k v xs) := by
  induction xs with
  | nil =>
    rw [put]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨hk,hv⟩
  | cons y ys ih =>
    obtain ⟨j,w⟩ := y
    obtain ⟨hj,hw⟩ := hs _ List.mem_cons_self
    rw [put]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨hj,?_⟩
        change (max v.1 w.1).natAbs ≤ n
        rcases le_total v.1 w.1 with h|h
        · rw [max_eq_right h]; exact hw
        · rw [max_eq_left h]; exact hv
      · exact hs.tail _ hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hj,hw⟩
      · exact ih hs.tail _ hx

theorem Safe.fold {xs : Rows (State b) A} (h : Safe n xs) : Safe n (collect xs) := by
  induction xs with
  | nil => intro x hx; simp [collect] at hx
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    obtain ⟨hk,hv⟩ := h _ List.mem_cons_self
    exact (ih h.tail).insert hk hv

theorem Safe.bind {xs : Rows (State b) A} {f : State b → Rows (State b) A}
    (h : Safe n xs) (next : ∀ k, Good k → Safe m (f k)) :
    Safe (n+m) (bindRows xs f) := by
  intro x hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ky,vy⟩ := h y hy
  obtain ⟨kz,vz⟩ := next y.1 ky z hz
  exact ⟨kz,(Int.natAbs_add_le _ _).trans (Nat.add_le_add vy vz)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Scores
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.intro_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.forget_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.edge_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.join_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.Safe.tail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.Safe.insert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.Safe.fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Scores.Safe.bind
