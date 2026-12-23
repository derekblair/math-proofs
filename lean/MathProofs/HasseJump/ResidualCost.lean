import MathProofs.HasseJump.TrialCost

/-! # Bounded folds for residual search and repeated augmentation -/
namespace HasseJump.Frontier.Residual
open HasseTreedepth Param
variable {α : Type} [Code α] {M : CostModel}

abbrev Frame := Network Port × List Port × List Arc
abbrev Path := Port × Network Port

def down (Q : List Port) (s : Frame) (_ : ℕ) : Frame :=
  match s.2.1.find? (fun x => decide (x ∈ Q.toFinset)) with
  | some _ => s
  | none =>
    match s.1.find? (crosses s.2.1.toFinset) with
    | none => s
    | some e => (s.1.erase e,e.2 :: s.2.1,e :: s.2.2)

def back (p : Path) (e : Arc) : Path :=
  if p.1 = e.2 then (e.1,e.swap :: p.2) else (p.1,e :: p.2)

theorem pts_down : PTS M fun q : List Port × Frame × ℕ => down q.1 q.2.1 q.2.2 := by
  have s : PTS M fun q : List Port × Frame × ℕ => q.2.1 := PTS.snd.fst'
  have t := pts_sink s.snd'.fst' PTS.fst
  have e := pts_crossing s.snd'.fst' s.fst'
  refine (PTS.cond' t.fst' s (PTS.cond' e.fst'
    ((pts_eraseArc s.fst' e.snd').pair ((PTS.cons' e.snd'.snd' s.snd'.fst').pair
      (PTS.cons' e.snd' s.snd'.snd'))) s)).of_eq fun q => ?_
  unfold down
  cases q.2.1.2.1.find? (fun x => decide (x ∈ q.1.toFinset)) <;>
    cases q.2.1.1.find? (crosses q.2.1.2.1.toFinset) <;> rfl

theorem pts_back : PTS M fun q : Unit × Path × Arc => back q.2.1 q.2.2 := by
  have e : PTS M fun q : Unit × Path × Arc => q.2.2 := PTS.snd.snd'
  have p : PTS M fun q : Unit × Path × Arc => q.2.1 := PTS.snd.fst'
  refine (PTS.cond' (pts_portEq p.fst' e.snd')
    (e.fst'.pair (PTS.cons' (e.snd'.pair e.fst') p.snd'))
    (p.fst'.pair (PTS.cons' e p.snd'))).of_eq fun q => ?_
  simp [back, Prod.swap]

def mass (s : Frame) := 2*csize s.1 + csize s.2.1 + csize s.2.2

theorem down_mass (Q : List Port) (s : Frame) (i : ℕ) :
    mass (down Q s i) ≤ mass s := by
  unfold down
  split
  · exact le_rfl
  split
  · exact le_rfl
  next e h =>
    have m := List.mem_of_find?_eq_some h
    have a := descent_size s.1 s.2.1 e m
    have b : csize s.1 = csize (e :: s.1.erase e) := by
      rw [csize_list,csize_list,(List.perm_cons_erase m).length_eq,
        ((List.perm_cons_erase m).map csize).sum_eq]
    rw [csize_cons] at b
    simp only [mass,csize_cons] at a ⊢
    omega

theorem pts_descend {Q : α → List Port} {S : α → Frame} {L : α → List ℕ}
    (q : PTS M Q) (s : PTS M S) (l : PTS M L) :
    PTS M fun a => (L a).foldl (down (Q a)) (S a) := by
  refine pts_foldl_gen pts_down q s l (s.2.add s.2) ?_
  intro a i _
  have aux (xs : List ℕ) (u : Frame) : mass (xs.foldl (down (Q a)) u) ≤ mass u := by
    induction xs generalizing u with
    | nil => exact le_rfl
    | cons j xs ih => exact (ih _).trans (down_mass _ _ _)
  have h := aux ((L a).take i) (S a)
  generalize ((L a).take i).foldl (down (Q a)) (S a) = v at *
  change csize v ≤ csize (S a) + csize (S a)
  simp only [mass] at h
  rw [show v = (v.1,v.2.1,v.2.2) from rfl,show S a = ((S a).1,(S a).2.1,(S a).2.2) from rfl]
  simp only [csize_prod]
  omega

theorem back_size (l : List Arc) (p : Path) :
    csize (l.foldl back p) ≤ csize p + 2*csize l := by
  induction l generalizing p with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons,csize_cons]
    apply (ih _).trans
    obtain ⟨x,y⟩ := e
    obtain ⟨z,E⟩ := p
    unfold back
    split <;> simp only [Prod.swap,csize_prod,csize_cons] <;> omega

theorem pts_unwind {P : α → Path} {L : α → List Arc} (p : PTS M P) (l : PTS M L) :
    PTS M fun a => (L a).foldl back (P a) := by
  refine pts_foldl_gen pts_back (PTS.const ()) p l (p.2.add (l.2.add l.2)) ?_
  intro a i _
  apply (back_size _ _).trans
  have h := csize_append ((L a).take i) ((L a).drop i)
  rw [List.take_append_drop] at h
  change csize (P a) + 2*csize ((L a).take i) ≤ csize (P a) + (csize (L a) + csize (L a))
  rw [csize_list ((L a).drop i)] at h
  omega

def finish (Q : List Port) (s : Frame) : Bool × List Port × Path :=
  let x := s.2.1.find? fun v => decide (v ∈ Q.toFinset)
  (x.isSome,s.2.1,s.2.2.foldl back (x.getD (0,false),s.1))

def interpret (z : Bool × List Port × Path) : Finset Port ⊕ Path :=
  bif z.1 then .inr z.2.2 else .inl z.2.1.toFinset

def restore (l : List Arc) : Finset Port ⊕ Path → Finset Port ⊕ Path
  | .inl C => .inl C
  | .inr p => .inr (l.foldl back p)

theorem down_spec (Q : List Port) (l : List ℕ) (E : Network Port) (R : List Port)
    (A : List Arc) (h : E.length ≤ l.length) :
    interpret (finish Q (l.foldl (down Q) (E,R,A))) =
      restore A (grow Q.toFinset (l.length+1) E R) := by
  induction l generalizing E R A with
  | nil =>
    have : E = [] := by simpa using h
    subst E
    rw [grow]
    cases hs : R.find? (fun x => decide (x ∈ Q.toFinset)) <;>
      simp [interpret,finish,hs,restore]
  | cons i l ih =>
    rw [List.foldl_cons,List.length_cons,grow]
    cases hs : R.find? (fun x => decide (x ∈ Q.toFinset)) with
    | some x =>
      have halt (u : List ℕ) : u.foldl (down Q) (E,R,A) = (E,R,A) := by
        induction u with
        | nil => rfl
        | cons j u hu => rw [List.foldl_cons]; simp only [down,hs]; exact hu
      simp [down,hs,halt,finish,interpret,restore]
    | none =>
      cases he : E.find? (crosses R.toFinset) with
      | none =>
        have halt (u : List ℕ) : u.foldl (down Q) (E,R,A) = (E,R,A) := by
          induction u with
          | nil => rfl
          | cons j u hu => rw [List.foldl_cons]; simp only [down,hs,he]; exact hu
        simp [down,hs,he,halt,finish,interpret,restore]
      | some e =>
        have m := List.mem_of_find?_eq_some he
        have b : (E.erase e).length ≤ l.length := by
          rw [List.length_erase_of_mem m]
          simp only [List.length_cons] at h
          omega
        simp only [down,hs,he]
        rw [ih _ _ _ b]
        cases grow Q.toFinset (l.length+1) (E.erase e) (e.2 :: R) with
        | inl C => rfl
        | inr p =>
          obtain ⟨x,F⟩ := p
          by_cases hx : x = e.2 <;> simp [restore,back,hx]

def search (P Q : List Port) (E : Network Port) :=
  finish Q ((List.range E.length).foldl (down Q) (E,P,[]))

theorem search_spec (P Q : List Port) (E : Network Port) :
    interpret (search P Q E) = grow Q.toFinset (E.length+1) E P := by
  have h := down_spec Q (List.range E.length) E P [] (by simp)
  rw [List.length_range] at h
  unfold search
  rw [h]
  cases grow Q.toFinset (E.length+1) E P <;> rfl

theorem pts_search {P Q : α → List Port} {E : α → Network Port}
    (p : PTS M P) (q : PTS M Q) (e : PTS M E) :
    PTS M fun i => search (P i) (Q i) (E i) := by
  have s := pts_descend q (e.pair (p.pair (PTS.const []))) (PTS.range' (PTS.length' e))
  have x := pts_sink s.snd'.fst' q
  exact x.fst'.pair (s.snd'.fst'.pair (pts_unwind (x.snd'.pair s.fst') s.snd'.snd'))

/-- A completed cut freezes the accumulator. While searching, the answer
list stays empty, including when the last unit of fuel buys an augmentation. -/
abbrev Acc := Network Port × Bool × List Port

def advance (P Q : List Port) (a : Acc) (_ : ℕ) : Acc :=
  let z := search P Q a.1
  bif a.2.1 then
    bif z.1 then (z.2.2.2,true,[]) else ([],false,z.2.1)
  else a

theorem pts_advance : PTS M fun q : (List Port × List Port) × Acc × ℕ =>
    advance q.1.1 q.1.2 q.2.1 q.2.2 := by
  have a : PTS M fun q : (List Port × List Port) × Acc × ℕ => q.2.1 := PTS.snd.fst'
  have z := pts_search PTS.fst.fst' PTS.fst.snd' a.fst'
  exact PTS.cond' a.snd'.fst' (PTS.cond' z.fst'
    (z.snd'.snd'.snd'.pair (PTS.const (true,[])))
    ((PTS.const []).pair ((PTS.const false).pair z.snd'.fst'))) a

theorem loop_spec (P Q : List Port) (l : List ℕ) (E : Network Port) :
    (l.foldl (advance P Q) (E,true,[])).2.2.toFinset =
      cut P Q.toFinset l.length E := by
  induction l generalizing E with
  | nil => simp [cut]
  | cons i l ih =>
    rw [List.length_cons,cut,← search_spec,List.foldl_cons]
    unfold advance interpret
    cases h : (search P Q E).1 with
    | true => exact ih _
    | false =>
      have halt (u : List ℕ) (R : List Port) :
          u.foldl (advance P Q) ([],false,R) = ([],false,R) := by
        induction u with
        | nil => rfl
        | cons j u hu => exact hu
      simp [halt]

theorem reached_size (P Q : List Port) (E : Network Port) :
    csize (search P Q E).2.1 ≤ 2*csize E + csize P + 1 := by
  have aux (xs : List ℕ) (u : Frame) : mass (xs.foldl (down Q) u) ≤ mass u := by
    induction xs generalizing u with
    | nil => exact le_rfl
    | cons j xs ih => exact (ih _).trans (down_mass _ _ _)
  have h := aux (List.range E.length) (E,P,[])
  simp only [mass,csize_nil] at h
  unfold search finish
  dsimp only
  omega

theorem loop_size (P Q : List Port) (l : List ℕ) (E : Network Port) :
    csize (l.foldl (advance P Q) (E,true,[])) ≤ 2*csize E + csize P + 8 := by
  induction l generalizing E with
  | nil =>
    have := csize_bool_le true
    simp only [List.foldl_nil,csize_prod,csize_nil]
    omega
  | cons i l ih =>
    rw [List.foldl_cons]
    have g := search_spec P Q E
    unfold interpret at g
    simp only [advance]
    cases h : (search P Q E).1 with
    | true =>
      rw [h] at g
      have sz := grow_size Q.toFinset _ E P (search P Q E).2.2.1 (search P Q E).2.2.2 g.symm
      exact (ih _).trans (by rw [sz])
    | false =>
      have halt (u : List ℕ) (R : List Port) :
          u.foldl (advance P Q) ([],false,R) = ([],false,R) := by
        induction u with
        | nil => rfl
        | cons j u hu => exact hu
      have := csize_bool_le false
      have := reached_size P Q E
      simp only [cond_false,cond_true,halt,csize_prod,csize_nil]
      omega

def cutList (P Q : List Port) (n : ℕ) (E : Network Port) :=
  ((List.range n).foldl (advance P Q) (E,true,[])).2.2

theorem cutList_eq (P Q : List Port) (n : ℕ) (E : Network Port) :
    (cutList P Q n E).toFinset = cut P Q.toFinset n E := by
  rw [cutList,loop_spec,List.length_range]

theorem pts_cutList {P Q : α → List Port} {E : α → Network Port} {N : α → ℕ}
    (p : PTS M P) (q : PTS M Q) (n : PTS M N) (e : PTS M E) :
    PTS M fun i => cutList (P i) (Q i) (N i) (E i) := by
  have h := pts_foldl_gen pts_advance (p.pair q) (e.pair (PTS.const (true,[])))
    (PTS.range' n) (((e.2.add e.2).add p.2).add (PolyIn.const 8)) fun i j _ => by
      rw [← two_mul]
      exact loop_size _ _ _ _
  exact h.snd'.snd'

end HasseJump.Frontier.Residual
