import URMPostorderBagChildren

/-!
One width guess. Charge every terminal assignment tested, including
both subtrees of an unsuccessful split. The fuel is an upper bound
on the current number of interior vertices.
-/
namespace URMSeparator.Build

abbrev Attempt := Nat × Option Bags

def merge (s : List Nat) (n : Nat) (a b : Attempt) : Attempt :=
  (n+a.1+b.1, do
    let l ← a.2
    let r ← b.2
    return .bag s n l r)

def leaf (U : List Nat) : Attempt := (0,some (.bag U 0 .empty .empty))

def grow (adj : Adj) (k : Nat) : Nat → List Nat → List Nat → Attempt
  | 0, X, I => leaf (X ++ I)
  | fuel+1, X, I =>
    let U := X ++ I
    if U.length ≤ 3*k+1 then leaf U else
    let W := U.take (3*k+1)
    let R := U.drop (3*k+1)
    let q := TerminalSearch.run adj U W k
    match q.2 with
    | none => (q.1,none)
    | some (D,p) =>
      let recSide := fun b => grow adj k fuel (border D p b W) (slice D p b R)
      merge (top D W) q.1 (recSide true) (recSide false)

def Outcome (adj : Adj) (U X : List Nat) (k : Nat) : Option Bags → Prop
  | none => ∀ d, ¬Tree.Witness adj U k d
  | some d => Result adj U X k d

variable {adj : Adj} {U X I W D : List Nat} {k n fuel : Nat} {p : Nat → Bool}
  {a b : Attempt}

private theorem merge_spec (hu : U.Nodup) (sub : X ⊆ W) (hw : W ⊆ U)
    (len : W.length = 3*k+1) (v : TerminalSearch.Valid adj U W k D p)
    (l : Outcome adj (border D p true U) (border D p true W) k a.2)
    (r : Outcome adj (border D p false U) (border D p false W) k b.2) :
    Outcome adj U X k (merge (top D W) n a b).2 := by
  simp only [merge]
  cases ea : a.2 with
  | none =>
    rw [ea] at l
    exact fun d w => l d (w.restrict (child hu v true).2.1)
  | some t =>
    rw [ea] at l
    cases eb : b.2 with
    | none =>
      rw [eb] at r
      exact fun d w => r d (w.restrict (child hu v false).2.1)
    | some u =>
      rw [eb] at r
      exact combine n sub hw len v l r

private theorem add_counts {i j m z t x y : Nat} (a : i+j < m) (b : z ≤ t)
    (l : x ≤ i*t) (r : y ≤ j*t) : z+x+y ≤ m*t := by
  have h := Nat.mul_le_mul_right t a
  rw [Nat.succ_mul,Nat.add_mul] at h
  omega

theorem grow_spec (hu : (X ++ I).Nodup) (bound : X.length ≤ 3*k)
    (enough : I.length ≤ fuel) :
    (grow adj k fuel X I).1 ≤ I.length * 3^(3*k+1) ∧
    Outcome adj (X ++ I) X k (grow adj k fuel X I).2 := by
  induction fuel generalizing X I with
  | zero =>
    exact ⟨Nat.zero_le _,single adj (fun _ m => List.mem_append_left _ m)
      (by rw [List.length_append]; omega)⟩
  | succ fuel ih =>
    let U := X ++ I
    let W := U.take (3*k+1)
    let R := U.drop (3*k+1)
    rw [grow]
    dsimp only
    split
    · exact ⟨Nat.zero_le _,single adj (fun _ m => List.mem_append_left _ m) ‹_›⟩
    rename_i large
    have len : W.length = 3*k+1 := by
      unfold W U
      rw [List.length_take]; omega
    have sub : X ⊆ W := by
      unfold W U
      rw [List.take_append,List.take_of_length_le (by omega)]
      exact fun _ m => List.mem_append_left _ m
    have hw : W ⊆ U := List.take_subset _ _
    have nd : W.Nodup := hu.sublist (List.take_sublist _ _)
    have short : R.length < I.length := by
      unfold R U
      rw [List.length_append] at large
      rw [List.length_drop,List.length_append]; omega
    have trials := TerminalSearch.trials adj U W k
    rw [len] at trials
    split
    · rename_i e
      refine ⟨Nat.le_trans trials (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
      intro d w
      obtain ⟨_,_,ok⟩ := Tree.Witness.separator w hu hw nd len
      rw [show TerminalSearch.search adj (X ++ I) W k = none from e] at ok
      contradiction
    · rename_i D p e
      have v := TerminalSearch.found hu hw (show TerminalSearch.search adj U W k =
        some (D,p) from e)
      have sm := consume D R p (hu.sublist (List.drop_sublist _ _))
      have children (b : Bool) :
          (grow adj k fuel (border D p b W) (slice D p b R)).1 ≤
            (slice D p b R).length * 3^(3*k+1) ∧
          Outcome adj (border D p b U) (border D p b W) k
            (grow adj k fuel (border D p b W) (slice D p b R)).2 := by
        obtain ⟨ok,_,size⟩ := child hu v b
        have eq : border D p b W ++ slice D p b R = border D p b U := by
          rw [border_append]
          unfold W R
          rw [List.take_append_drop]
        rw [← eq] at ok ⊢
        exact ih ok size (by cases b <;> omega)
      exact ⟨add_counts (Nat.lt_of_le_of_lt sm short) trials (children true).1 (children false).1,
        merge_spec hu sub hw len v (children true).2 (children false).2⟩

end URMSeparator.Build

#print axioms URMSeparator.Build.grow
#print axioms URMSeparator.Build.grow_spec
