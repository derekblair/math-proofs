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

theorem pts_inList {D : α → List ℕ} {X : α → ℕ} (d : PTS M D) (x : PTS M X) :
    PTS M fun a => decide (X a ∈ (D a).toFinset) := by
  refine (pts_anyB d (PTS.eq' PTS.snd (pts_up x))).of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

theorem pts_listing {L D : α → List ℕ} (l : PTS M L) (d : PTS M D) :
    PTS M fun a => listing (L a) (D a).toFinset :=
  PTS.filter₂ l (pts_inList (pts_up d) PTS.snd)

theorem pts_links {L D : α → List ℕ} {G : α → List (List Bool)}
    (l : PTS M L) (d : PTS M D) (g : PTS M G) :
    PTS M fun a => links (L a) (fun x y => entry (G a) x y) (D a).toFinset := by
  have r := pts_up (β := ℕ × ℕ) g
  have pred := (pts_inList (pts_up (β := ℕ × ℕ) d) PTS.snd.fst').and'
    ((pts_inList (pts_up d) PTS.snd.snd').and'
      ((pts_entry r PTS.snd.fst' PTS.snd.snd').or' (pts_entry r PTS.snd.snd' PTS.snd.fst')))
  have edges := PTS.filter₂ (P := fun a (e : ℕ × ℕ) =>
    decide (e.1 ∈ (D a).toFinset) && (decide (e.2 ∈ (D a).toFinset) &&
    (entry (G a) e.1 e.2 || entry (G a) e.2 e.1))) (PTS.product' l l) pred
  refine (PTS.map₂ (F := fun _ e => ((e.1,true),(e.2,false))) edges
    ((PTS.snd.fst'.pair (PTS.const true)).pair (PTS.snd.snd'.pair (PTS.const false)))).of_eq
      fun a => ?_
  simp [links]

theorem pts_network {L D : α → List ℕ} {G : α → List (List Bool)} {K : α → ℕ}
    (l : PTS M L) (d : PTS M D) (g : PTS M G) (k : PTS M K) :
    PTS M fun a => network (L a) (fun x y => entry (G a) x y) (K a) (D a).toFinset := by
  have base := PTS.map₂ (F := fun _ (x : ℕ) => ((x,false),(x,true))) (pts_listing l d)
    ((PTS.snd.pair (PTS.const false)).pair (PTS.snd.pair (PTS.const true)))
  have copies := PTS.flatMap₂ (F := fun a _ =>
    links (L a) (fun x y => entry (G a) x y) (D a).toFinset)
    (PTS.range' (k.add (PTS.const 1))) (pts_up (pts_links l d g))
  refine (PTS.append' base copies).of_eq fun a => ?_
  simp [network,List.flatMap_def,List.map_const']

namespace Residual
variable [DecidableEq V]

/-- Charging a reached vertex to its removed arc bounds every descent. -/
theorem descent_size (E : Network V) (R : List V) (e : V × V) (m : e ∈ E) :
    csize (E.erase e) + csize (e.2 :: R) < csize E + csize R := by
  have h : csize E = csize (e :: E.erase e) := by
    rw [csize_list,csize_list, (List.perm_cons_erase m).length_eq,
      ((List.perm_cons_erase m).map csize).sum_eq]
  rw [h,csize_cons,csize_cons]
  have := csize_snd_le e
  obtain ⟨a,b⟩ := e
  simp only [csize_prod] at *
  omega

/-- Augmentations conserve the exact code size, even with parallel arcs. -/
theorem grow_size (Q : Finset V) (n : ℕ) (E : Network V) (R : List V)
    (x : V) (F : Network V) (h : grow Q n E R = .inr (x,F)) :
    csize F = csize E := by
  induction n generalizing E R x F with
  | zero => simp [grow] at h
  | succ n ih =>
    rw [grow] at h
    cases hs : R.find? (fun y => decide (y ∈ Q)) with
    | some y => simp [hs] at h; rw [h.2]
    | none =>
      simp only [hs] at h
      cases he : E.find? (crosses R.toFinset) with
      | none => simp [he] at h
      | some e =>
        have m := List.mem_of_find?_eq_some he
        have eq : csize E = csize (e :: E.erase e) := by
          rw [csize_list,csize_list, (List.perm_cons_erase m).length_eq,
            ((List.perm_cons_erase m).map csize).sum_eq]
        simp only [he] at h
        cases g : grow Q n (E.erase e) (e.2 :: R) with
        | inl C => simp [g] at h
        | inr p =>
          obtain ⟨y,B⟩ := p
          have i := ih _ _ _ _ g
          simp only [g] at h
          rw [eq,csize_cons]
          split at h <;> simp only [Sum.inr.injEq,Prod.mk.injEq] at h <;>
            rw [← h.2,csize_cons,i]
          obtain ⟨a,b⟩ := e
          simp [add_comm]

abbrev Port := ℕ × Bool

private theorem pts_portEq {X Y : α → Port} (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => decide (X a = Y a) := by
  refine ((PTS.eq' x.fst' y.fst').and' (PTS.cond' x.snd' y.snd' y.snd'.not')).of_eq
    fun a => ?_
  simp only [Prod.ext_iff]
  cases (X a).2 <;> cases (Y a).2 <;> simp

theorem pts_portMem {L : α → List Port} {X : α → Port} (l : PTS M L) (x : PTS M X) :
    PTS M fun a => decide (X a ∈ (L a).toFinset) := by
  refine (pts_anyB l (pts_portEq PTS.snd (pts_up x))).of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

omit [DecidableEq V] in
theorem pts_first {L : α → List V} {P : α → V → Bool}
    (l : PTS M L) (p : PTS M fun q : α × V => P q.1 q.2) (d : V) :
    PTS M fun a => (((L a).find? (P a)).isSome, ((L a).find? (P a)).getD d) := by
  refine ((pts_anyB l (F := fun q => P q.1 q.2) p).pair
    (PTS.getD' (PTS.filter₂ l p) (PTS.const 0) d)).of_eq fun a => ?_
  induction L a with
  | nil => rfl
  | cons x xs ih =>
    cases h : P a x <;> simp [List.find?,List.filter,h,List.any] at ih ⊢
    exact ih

theorem pts_sink {R Q : α → List Port} (r : PTS M R) (q : PTS M Q) :
    PTS M fun a =>
      let x := (R a).find? fun v => decide (v ∈ (Q a).toFinset)
      (x.isSome,x.getD (0,false)) :=
  pts_first r (pts_portMem (pts_up q) PTS.snd) _

theorem pts_crossing {R : α → List Port} {E : α → Network Port}
    (r : PTS M R) (e : PTS M E) :
    PTS M fun a =>
      let x := (E a).find? (crosses (R a).toFinset)
      (x.isSome,x.getD ((0,false),(0,false))) := by
  refine pts_first e ?_ _
  refine ((pts_portMem (pts_up r) PTS.snd.fst').and'
    (pts_portMem (pts_up r) PTS.snd.snd').not').of_eq fun a => ?_
  simp [crosses]

abbrev Arc := Port × Port

private def skipFirst (e : Arc) (q : Bool × List Arc) (a : Arc) :=
  bif !q.1 && decide (a = e) then (true,q.2) else (q.1,a :: q.2)

private theorem skip_spec (e : Arc) (l acc : List Arc) (b : Bool) :
    (l.foldl (skipFirst e) (b,acc)).2 =
      (if b then l else l.erase e).reverse ++ acc := by
  induction l generalizing acc b with
  | nil => cases b <;> simp
  | cons a l ih =>
    cases b <;> by_cases h : a = e <;>
      simp [skipFirst,h,ih]

private theorem erase_size (l : List Arc) (e : Arc) :
    csize (l.erase e) ≤ csize l := by
  by_cases h : e ∈ l
  · have p := List.perm_cons_erase h
    have eq : csize l = csize (e :: l.erase e) := by
      rw [csize_list,csize_list,p.length_eq,(p.map csize).sum_eq]
    rw [eq,csize_cons]
    omega
  · rw [List.erase_of_not_mem h]

theorem pts_eraseArc {E : α → List Arc} {A : α → Arc} (e : PTS M E) (a : PTS M A) :
    PTS M fun x => (E x).erase (A x) := by
  have step : PTS M fun q : Arc × (Bool × List Arc) × Arc =>
      skipFirst q.1 q.2.1 q.2.2 := by
    have test : PTS M fun q : Arc × (Bool × List Arc) × Arc =>
        decide (q.2.2 = q.1) := by
      refine ((pts_portEq PTS.snd.snd'.fst' PTS.fst.fst').and'
        (pts_portEq PTS.snd.snd'.snd' PTS.fst.snd')).of_eq fun q => ?_
      apply Bool.eq_iff_iff.mpr
      simp [Prod.ext_iff]
    exact PTS.cond' (PTS.snd.fst'.fst'.not'.and' test)
      ((PTS.const true).pair PTS.snd.fst'.snd')
      (PTS.snd.fst'.fst'.pair (PTS.cons' PTS.snd.snd' PTS.snd.fst'.snd'))
  have loop := pts_foldl_gen step a (PTS.const (false,[])) e (e.2.add (PolyIn.const 3))
    fun x i _ => by
      let q := ((E x).take i).foldl (skipFirst (A x)) (false,[])
      change csize q ≤ csize (E x) + 3
      have h : q.2 = (((E x).take i).erase (A x)).reverse := by
        simp [q,skip_spec]
      rw [show q = (q.1,q.2) from rfl,csize_prod,h,reverse_size]
      have := csize_bool_le q.1
      have := (erase_size _ (A x)).trans (take_size (E x) i)
      omega
  refine (pts_reverse loop.snd').of_eq fun x => ?_
  simp [skip_spec]

end Residual
end HasseJump.Frontier
