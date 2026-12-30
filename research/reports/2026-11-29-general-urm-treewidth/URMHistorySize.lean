import URMVisits

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice
variable {R : Type} [CommRing R] {b : ℕ}

theorem history_good (X : R) (t : Tree b) : Sound (histories (compile X t)) := by
  induction t with
  | empty =>
    rw [compile,histories]
    intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact initial_good b
  | add x t ih =>
    rw [compile,histories]
    exact sound_bind ih (fun _ h => sound_intro x h)
  | drop x t ih =>
    rw [compile,histories]
    exact sound_bind ih (fun _ h => sound_forget x h)
  | edge x y req allow w t ih =>
    rw [compile,histories]
    exact sound_bind ih (fun _ h => sound_edge X x y req allow w h)
  | join l r hl hr =>
    rw [compile,histories]
    exact sound_bind hl (fun _ h => sound_bind hr (fun _ q => sound_join h q))

theorem bind_length (xs : Rows (State b) R) (g : State b → Rows (State b) R) (c : ℕ)
    (hs : Sound xs) (hg : ∀ u, Good u → (g u).length ≤ c) :
    (bindRows xs g).length ≤ xs.length * c := by
  unfold bindRows
  rw [List.length_flatMap]
  calc
    _ ≤ (xs.map fun _ => c).sum := List.sum_le_sum fun x hx => by
      simp only [URMChoice.extend,List.length_map]
      exact hg x.1 (hs x hx)
    _ = xs.length * c := by simp

theorem enumerate_length {E : Type} [Fintype E] (a : Fin b → Bool)
    {q : ℕ} (f : Fin q → E) (hf : Function.Surjective f) (s : Finset (Code (Pins a E))) :
    (enumerate a f hf s).length = s.card := (enumeration a f hf s).2.2

theorem insertCodes_length {n m : ℕ} (s : Row b n m) :
    (insertCodes s).length = (Introduce.cells s).card := by
  unfold insertCodes
  exact enumerate_length s.1 (Fin.cases none some : Fin (m+1) → Option (Fin m)) (by
    intro v
    cases v with
    | none => exact ⟨0,rfl⟩
    | some i => exact ⟨i.succ,by simp⟩) (Introduce.cells s)

theorem intro_length (x : Fin b) (u : State b) (h : Good u) :
    (introduce (R := R) x u).length ≤ branches b := by
  simp only [introduce]
  split
  · exact Nat.zero_le _
  · simp only [List.length_cons,List.length_map,insertCodes_length,branches]
    exact Nat.add_le_add_right (intro_bound u.2.2 h.2.2.1) _

theorem two_branches (b : ℕ) : 2 ≤ branches b := by
  have : 0 < (7*b+2)^(7*b+1) := by positivity
  unfold branches
  omega

theorem option_length {A : Type} (o : Option A) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem drop_length (x : Fin b) (u : State b) :
    (forget (R := R) x u).length ≤ branches b := by
  rw [forget,List.length_map]
  exact (option_length _).trans (le_trans (by decide : 1 ≤ 2) (two_branches b))

theorem edge_length (X : R) (x y : Fin b) (r a : Bool) (w : ℤ) (u : State b) :
    (edge X x y r a w u).length ≤ branches b := by
  have l := option_length (Edge.branch u.2.2 x y false)
  have q := option_length (Edge.branch u.2.2 x y true)
  apply le_trans _ (two_branches b)
  cases r <;> cases a <;>
    simp only [edge,Bool.false_eq_true,ite_true,ite_false,List.length_append,
      List.length_nil,List.length_map] <;> omega

theorem join_length (u v : State b) (hu : Good u) (hv : Good v) :
    (join (R := R) u v).length ≤ branches b := by
  rw [join,List.length_map]
  refine (List.length_filterMap_le ..).trans ?_
  simp only [joinCodes,enumerate_length,branches]
  exact (join_bound u.2.2 v.2.2 hu.2.2.1 hv.2.2.1).trans (Nat.le_succ _)

/-- Count list positions before filtering or merging equal keys. At a
join, each ordered pair of child histories gets its own local budget. -/
theorem history_length (X : R) (t : Tree b) :
    (histories (compile X t)).length ≤ branches b ^ total (fun _ => 1) t := by
  induction t with
  | empty =>
    simp only [compile,histories,List.length_cons,List.length_nil,total,pow_one]
    exact le_trans (by decide : 1 ≤ 2) (two_branches b)
  | add x t ih =>
    rw [compile,histories,total,pow_succ]
    exact (bind_length _ _ (branches b) (history_good X t) (intro_length x)).trans
      (Nat.mul_le_mul_right _ ih)
  | drop x t ih =>
    rw [compile,histories,total,pow_succ]
    exact (bind_length _ _ (branches b) (history_good X t) (fun u _ => drop_length x u)).trans
      (Nat.mul_le_mul_right _ ih)
  | edge x y req allow w t ih =>
    rw [compile,histories,total,pow_succ]
    exact (bind_length _ _ (branches b) (history_good X t)
      (fun u _ => edge_length X x y req allow w u)).trans (Nat.mul_le_mul_right _ ih)
  | join l r hl hr =>
    rw [compile,histories,total,pow_succ,pow_add,mul_assoc]
    refine (bind_length _ _ _ (history_good X l) ?_).trans (Nat.mul_le_mul_right _ hl)
    intro u hu
    exact (bind_length _ _ (branches b) (history_good X r) (fun v hv => join_length u v hu hv)).trans
      (Nat.mul_le_mul_right _ hr)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.bind_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.enumerate_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.insertCodes_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.intro_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.two_branches
#print axioms URMForestLift.Reduction.Summary.Bits.Program.option_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.drop_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.edge_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_length
