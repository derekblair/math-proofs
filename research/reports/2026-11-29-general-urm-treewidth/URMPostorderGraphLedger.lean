import URMPostorderGraphCommit

/-!
A ledger for the service between offers. The script controls stack
depth even on words outside the clock schedule. A key occurs at most
once in each operand, saved frame and intermediate accumulator. No
bound on the number of successful proposals is assumed.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Ledger
open Trial Script
variable {p w t j h R D C : Nat} {best : Keyed.Best} {branch : Keyed.Branch t j}

/-- The two local payload obligations. A worker may reject a proposal. -/
structure Limited (best : Keyed.Best) (branch : Keyed.Branch t j) (R : Nat) : Prop where
  compete : ∀ x y : Word, x.length = R → y.length = R → (best x y).length = R
  offer : ∀ c x y i z, branch c x y i = some z → z.2.length = R

def Packed (j R : Nat) (xs : Table) :=
  ∃ ys : List (Keyed.Entry j), xs = ys.map Keyed.pack ∧ (Keyed.keys ys).Nodup ∧
    ∀ y ∈ ys, y.2.length = R

theorem vacant : Packed j R [] :=
  ⟨[],rfl,List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩

variable {x : Table} {e : Env t}

theorem insert (lim : Limited best branch R) (ok : Packed j R x)
    (z : Keyed.Entry j) (small : z.2.length = R) :
    Packed j R (Keyed.insert j best (Keyed.pack z) x) := by
  obtain ⟨ys,rfl,nd,fit⟩ := ok
  refine ⟨_,Keyed.insert_eq best z ys,Keyed.distinct_put best z ys nd,?_⟩
  clear nd
  induction ys with
  | nil =>
    intro y hy
    have : y = z := List.mem_singleton.mp hy
    rw [this]; exact small
  | cons a ys ih =>
    intro y hy
    have small' := fit a List.mem_cons_self
    have rest : ∀ b ∈ ys, b.2.length = R := fun b m => fit b (List.mem_cons_of_mem _ m)
    rw [Keyed.put] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | m
      · exact lim.compete _ _ small small'
      · exact rest _ m
    · rcases List.mem_cons.mp hy with rfl | m
      · exact small'
      · exact ih rest _ m

abbrev work (best : Keyed.Best) (branch : Keyed.Branch t j) := jobs (Keyed.rules best branch)

theorem update (lim : Limited best branch R) (ok : Packed j R x) (e : Env t) (h i : Nat) :
    Packed j R ((work best branch).add j h e i x) := by
  rw [Jobs.add]
  simp only [Jobs.proposal,work,jobs,Keyed.rules,grid,atRow]
  cases (args e).1[i / (2^j * 2^h)]? with
  | none => exact ok
  | some a =>
    cases (args e).2.1[i % (2^j * 2^h) / 2^h]? with
    | none => exact ok
    | some b =>
      simp only [Option.bind_some]
      cases q : branch (e.1.headD .leaf) a b (i % (2^j * 2^h) % 2^h) with
      | none => exact ok
      | some z => exact insert lim ok z (lim.offer _ _ _ _ z q)

/-- Each source command can create at most one table. C counts two-bit
symbols in the entire original script. -/
structure Valid (w j R D C : Nat) (e : Env t) (x : Table) : Prop where
  safe : Close.Safe e.1 e.2.length
  code : Commit.exactCode w e.1
  tape : (Trial.Cursor.file w e.1).length ≤ C
  depth : e.1.length + e.2.length ≤ D
  tables : ∀ y ∈ e.2, Packed j R y
  acc : Packed j R x

theorem start (d : Code p w t) (j R : Nat) :
    Valid w j R d.nodes (Tape.file d).length (emit d [],[]) [] := by
  refine ⟨Close.script d [] 0 trivial,Tape.recover d,Nat.le_refl _,?_,?_,vacant⟩
  · simp only [length_emit,List.length_nil,Nat.add_zero,Nat.le_refl]
  · exact fun _ m => False.elim (List.not_mem_nil m)

theorem tail (w : Nat) (cs : List (Cmd t)) :
    (Trial.Cursor.file w cs.tail).length ≤ (Trial.Cursor.file w cs).length := by
  cases cs with
  | nil => exact Nat.le_refl _
  | cons c cs =>
    simp only [Trial.Cursor.file,Lookup.encode,List.tail_cons,List.map_cons,
      List.flatMap_cons,List.length_append]
    omega

theorem rest (e : Env t) :
    (args e).2.2.length ≤ e.2.length ∧ ∀ y ∈ (args e).2.2, y ∈ e.2 := by
  obtain ⟨cs,ts⟩ := e
  unfold args
  split <;> simp_all <;> grind

theorem save (s : Valid w j R D C e x) (live : e.1 ≠ []) :
    Valid w j R D C (Close.saved e x) [] := by
  obtain ⟨le,sub⟩ := rest e
  refine ⟨Close.advance e x s.safe,Commit.suffix s.code,Nat.le_trans (tail w e.1) s.tape,
    ?_,?_,vacant⟩
  · have := s.depth
    have := List.length_pos_iff.mpr live
    simp only [Close.saved,List.length_tail,List.length_cons]
    omega
  · intro y m
    rcases List.mem_cons.mp m with rfl | h
    · exact s.acc
    · exact s.tables _ (sub _ h)

theorem advance (s : Valid w j R D C e x) (live : e.1 ≠ [])
    (lim : Limited best branch R) (h i : Nat) :
    let y := (work best branch).event j h i (e,x)
    Valid w j R D C y.1 y.2 := by
  have q : Valid w j R D C e ((work best branch).add j h e i x) :=
    {s with acc := update lim s.acc e h i}
  by_cases z : i = 0
  · simp only [Jobs.event,ite_eq_left z]
    exact save q live
  · simp only [Jobs.event,ite_eq_right z]
    exact q

def frame (j R : Nat) := 2^j * (j+R+1)

theorem size (ok : Packed j R x) : Switch.size x ≤ frame j R := by
  obtain ⟨ys,rfl,nd,fit⟩ := ok
  have small : ys.length ≤ 2^j := by
    have := nd.length_le_of_subset (l₂ := List.finRange (2^j)) (fun i _ => List.mem_finRange i)
    simpa only [Keyed.keys,List.length_map,List.length_finRange] using this
  refine Nat.le_trans (Lookup.encoded_bound (p := j+R) ?_) ?_
  · intro y m
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    rw [Keyed.pack,List.length_append,length_word]
    exact Nat.add_le_add_left (Nat.le_of_eq (fit z hz)) _
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ small

theorem operands (s : Valid w j R D C e x) :
    Switch.size (args e).1 ≤ frame j R ∧ Switch.size (args e).2.1 ≤ frame j R := by
  have dummyFit : Switch.size dummy ≤ frame j R := by
    change 1 ≤ _
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have mem : ∀ y ∈ e.2, Switch.size y ≤ frame j R := fun y m => size (s.tables y m)
  obtain ⟨cs,ts⟩ := e
  clear s
  cases cs with
  | nil => exact ⟨dummyFit,dummyFit⟩
  | cons c cs =>
    cases c with
    | leaf => exact ⟨dummyFit,dummyFit⟩
    | one =>
      cases ts with
      | nil => exact ⟨dummyFit,dummyFit⟩
      | cons => exact ⟨mem _ List.mem_cons_self,dummyFit⟩
    | join =>
      cases ts with
      | nil => exact ⟨dummyFit,dummyFit⟩
      | cons y ts =>
        cases ts with
        | nil => exact ⟨dummyFit,dummyFit⟩
        | cons => exact ⟨mem _ (List.mem_cons_of_mem _ List.mem_cons_self),mem _ List.mem_cons_self⟩

theorem waiting (s : Valid w j R D C e x) :
    (Switch.stack (args e).2.2).length ≤ D*(frame j R+1) := by
  have aux (ys : List Table) (ok : ∀ y ∈ ys, Packed j R y) :
      (Switch.stack ys).length ≤ ys.length*(frame j R+1) := by
    induction ys with
    | nil => simp [Switch.stack]
    | cons y ys ih =>
      have first := size (ok y List.mem_cons_self)
      have last := ih (fun z m => ok z (List.mem_cons_of_mem _ m))
      simp only [Switch.stack,List.flatMap_cons,Switch.stash,List.length_append,List.length_map,
        List.length_reverse,List.length_cons,List.length_nil,Nat.succ_mul,Switch.size] at *
      omega
  obtain ⟨le,sub⟩ := rest e
  have := s.depth
  exact Nat.le_trans (aux _ (fun y m => s.tables y (sub y m))) (Nat.mul_le_mul_right _ (by omega))

end URMBitRun.Graph.Ledger

#print axioms URMBitRun.Graph.Ledger.insert
#print axioms URMBitRun.Graph.Ledger.update
#print axioms URMBitRun.Graph.Ledger.start
#print axioms URMBitRun.Graph.Ledger.advance
#print axioms URMBitRun.Graph.Ledger.size
#print axioms URMBitRun.Graph.Ledger.operands
#print axioms URMBitRun.Graph.Ledger.waiting
