import MathProofs.HasseJump.Terminal
import MathProofs.HasseJump.Cost

/-! # Cost of the ternary search space at a separator -/
namespace HasseJump.Frontier
open HasseTreedepth Param

variable {V α : Type} [Code V] [Code α] {M : CostModel}

private theorem reverse_size (l : List V) : csize l.reverse = csize l := by
  simp [csize_list]

private theorem take_size (l : List V) (i : ℕ) : csize (l.take i) ≤ csize l := by
  have h := csize_append (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  rw [csize_list (l.drop i)] at h
  omega

theorem pts_reverse {L : α → List V} (h : PTS M L) : PTS M fun a => (L a).reverse := by
  have step : PTS M fun q : Unit × List V × V => q.2.2 :: q.2.1 :=
    PTS.cons' PTS.snd.snd' PTS.snd.fst'
  have eq (l : List V) : l.foldl (fun acc x => x :: acc) [] = l.reverse := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih => simp [List.foldl_append, ih]
  refine (pts_foldl_gen step (PTS.const ()) (PTS.const []) h h.2 ?_).of_eq fun _ => (eq _).symm
  intro x i _
  rw [eq, reverse_size]
  exact take_size _ _

abbrev Pattern (V : Type) := List V × List V

theorem assignment_size (l : List V) (p : Pattern V) (hp : p ∈ assignments l) :
    csize p ≤ csize l + 2 := by
  induction l generalizing p with
  | nil => simp [assignments] at hp; simp [hp]
  | cons x l ih =>
    simp only [assignments,List.mem_append,List.mem_map] at hp
    rcases hp with ((⟨⟨a,b⟩,h,rfl⟩|⟨⟨a,b⟩,h,rfl⟩)|h)
    · specialize ih (a,b) h
      simp only [csize_prod,csize_cons] at *
      omega
    · specialize ih (a,b) h
      simp only [csize_prod,csize_cons] at *
      omega
    · exact (ih p h).trans (by rw [csize_cons]; omega)

theorem assignments_size (l : List V) :
    csize (assignments l) ≤ 3^l.length * (csize l + 3) + 1 := by
  have h := sum_map_le_of_mem (assignment_size l)
  rw [csize_list, assignments_length]
  rw [assignments_length] at h
  nlinarith

private def extend (ps : List (Pattern V)) (x : V) :=
  ps.map (fun p => (x :: p.1,p.2)) ++ ps.map (fun p => (p.1,x :: p.2)) ++ ps

omit [Code V] in
private theorem fold_extend (l : List V) :
    l.foldl extend [([],[])] = assignments l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [List.foldl_append, ih, assignments, extend]

theorem pts_assignments {L : α → List V} (h : PTS M L)
    (hp : PolyIn (fun a => 3^(L a).length) csize) :
    PTS M fun a => assignments (L a) := by
  have step : PTS M fun q : Unit × List (Pattern V) × V => extend q.2.1 q.2.2 :=
    PTS.append' (PTS.append'
      (PTS.map₂ PTS.snd.fst' ((PTS.cons' PTS.fst.snd'.snd' PTS.snd.fst').pair PTS.snd.snd'))
      (PTS.map₂ PTS.snd.fst' (PTS.snd.fst'.pair (PTS.cons' PTS.fst.snd'.snd' PTS.snd.snd'))))
      PTS.snd.fst'
  refine (pts_foldl_gen step (PTS.const ()) (PTS.const [([],[])]) (pts_reverse h)
    ((hp.mul (h.2.add (PolyIn.const 3))).add (PolyIn.const 1)) ?_).of_eq fun a => ?_
  · intro a i _
    rw [fold_extend]
    apply (assignments_size _).trans
    simp only [List.length_reverse,List.length_take,reverse_size]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (min_le_right _ _)) (Nat.add_le_add_right ((take_size _ _).trans
        (reverse_size _).le) _)) _
  · rw [fold_extend,List.reverse_reverse]

/-- Unary padding pays for the number of trials, independently of vertex codes. -/
abbrev Trials (V : Type) := {q : List V × ℕ // 3^q.1.length ≤ q.2}

instance : Code (Trials V) := Code.via Subtype.val Subtype.val_injective

def smallSides (m : ℕ) (p : Pattern V) :=
  decide (4*p.1.length ≤ 3*m ∧ 4*p.2.length ≤ 3*m)

theorem pts_trials : PTS M fun q : Trials V =>
    (assignments q.val.1).filter (smallSides q.val.1.length) := by
  have v : PTS M fun q : Trials V => q.val :=
    (PTS.ident (M := M)).recode (g := fun q : Trials V => q.val) fun _ => rfl
  have p := pts_assignments v.fst' (v.snd'.2.mono fun q => q.property.trans
    (by rw [csize_nat]; exact Nat.le_succ _))
  have b := (PTS.const 3).mul (PTS.length' (pts_up (β := Pattern V) v.fst'))
  refine (PTS.filter₂ (P := fun (a : Trials V) (p : Pattern V) => decide (4*p.1.length ≤ 3*a.val.1.length) && decide (4*p.2.length ≤ 3*a.val.1.length)) p ((PTS.le' ((PTS.const 4).mul (PTS.length' PTS.snd.fst')) b).and'
    (PTS.le' ((PTS.const 4).mul (PTS.length' PTS.snd.snd')) b))).of_eq fun q => ?_
  unfold smallSides
  congr 1

omit [Code V] in
theorem tryPattern_filter [DecidableEq V] (xs : List V) (G : V → V → Prop)
    [DecidableRel G] (k : ℕ) (D W : Finset V) (ps : List (Pattern V)) :
    (ps.filter (smallSides W.card)).findSome? (tryPattern xs G k D W) =
      ps.findSome? (tryPattern xs G k D W) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : 4*p.1.length ≤ 3*W.card ∧ 4*p.2.length ≤ 3*W.card
    · simp [List.filter,smallSides,h,List.findSome?] at ih ⊢
      rw [ih]
    · simp [List.filter,smallSides,h,List.findSome?,tryPattern] at ih ⊢
      exact ih

end HasseJump.Frontier
