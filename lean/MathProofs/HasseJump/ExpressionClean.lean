import MathProofs.HasseJump.ExpressionSearch
import MathProofs.HasseJump.CountSeed

/-! # Checking the legality of generated postorder expressions

Every pool entry already has the right arities and in-range names.
This check detects overlapping operands even deep inside a fork, and
rejects links between identical colours. No parser for arbitrary tapes
is needed in the search.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax CountProgram.Targets

def leaves (w : Tape) := (w.filter fun p => decide (p.1 = 1)).map fun p => p.2.2

def distinctLink (p : OpCode) := !(decide (p.1 = 4) && decide (p.2.1 = p.2.2))

def clean (w : Tape) :=
  decide (classCount (leaves w) = (leaves w).length) && w.all distinctLink

private theorem unique_iff (l : List ℕ) : classCount l = l.length ↔ l.Nodup := by
  induction l with
  | nil => simp [classCount]
  | cons x l ih =>
    by_cases h : x ∈ l
    · have le := (List.dedup_sublist l).length_le
      rw [classCount,List.dedup_cons_of_mem h,List.length_cons,List.nodup_cons]
      exact ⟨fun eq => by omega,fun p => (p.1 h).elim⟩
    · rw [classCount,List.dedup_cons_of_notMem h,List.length_cons,List.length_cons,
        List.nodup_cons]
      exact ⟨fun e => ⟨h,ih.mp (Nat.succ.inj e)⟩,fun p => congrArg Nat.succ (ih.mpr p.2)⟩

variable {n k : ℕ}

private theorem origin (t : Term (Fin n) (Fin k)) (i : ℕ) :
    i ∈ leaves (named t) ↔ ∃ x ∈ t.verts, x.val = i := by
  induction t with
  | empty j => simp [leaves,named,encode,Term.verts]
  | leaf x j => simp [leaves,named,encode,Term.verts,eq_comm]
  | fork l r il ir =>
    have e : leaves (named (.fork l r)) = leaves (named l) ++ leaves (named r) := by
      simp [leaves,named,encode]
    rw [e,List.mem_append,il,ir,Term.verts]
    have distrib (a b c : Prop) : (a ∨ b) ∧ c ↔ (a ∧ c) ∨ (b ∧ c) := by tauto
    simp only [Finset.mem_union,distrib,exists_or]
  | paint i j t ih => simpa [leaves,named,encode,Term.verts] using ih
  | link i j t ih => simpa [leaves,named,encode,Term.verts] using ih

private theorem separate (l r : Term (Fin n) (Fin k)) :
    (∀ a ∈ leaves (named l), ∀ b ∈ leaves (named r), a ≠ b) ↔
      ∀ x ∈ l.verts, x ∉ r.verts := by
  constructor
  · intro h x hl hr
    exact h _ ((origin l _).mpr ⟨x,hl,rfl⟩) _ ((origin r _).mpr ⟨x,hr,rfl⟩) rfl
  · intro h a ha b hb e
    obtain ⟨x,hx,rfl⟩ := (origin l a).mp ha
    obtain ⟨y,hy,rfl⟩ := (origin r b).mp hb
    exact h x hx ((Fin.ext e : x = y).symm ▸ hy)

theorem clean_iff (t : Term (Fin n) (Fin k)) : clean (named t) = true ↔ t.Valid := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,unique_iff]
  induction t with
  | empty i => simp [leaves,named,encode,distinctLink,Term.Valid]
  | leaf x i => simp [leaves,named,encode,distinctLink,Term.Valid]
  | fork l r il ir =>
    have e : leaves (named (.fork l r)) = leaves (named l) ++ leaves (named r) := by
      simp [leaves,named,encode]
    have a : (named (.fork l r)).all distinctLink =
        ((named l).all distinctLink && (named r).all distinctLink) := by
      simp [named,encode,distinctLink]
    rw [e,a,List.nodup_append,separate,Bool.and_eq_true,Term.Valid,← il,← ir]
    tauto
  | paint i j t ih => simpa [leaves,named,encode,distinctLink,Term.Valid] using ih
  | link i j t ih =>
    rw [Term.Valid,← ih]
    simp [leaves,named,encode,distinctLink,Fin.val_inj,and_assoc]

theorem pts_clean {M : CostModel} : PTS M clean := by
  have l : PTS M leaves := PTS.map₂ (F := fun _ (p : OpCode) => p.2.2)
    (PTS.filter₂ (P := fun _ (p : OpCode) => decide (p.1 = 1)) PTS.ident
      (PTS.eq' PTS.snd.fst' (PTS.const 1))) PTS.snd.snd'.snd'
  have links : PTS M fun q : Tape × OpCode => distinctLink q.2 :=
    ((PTS.eq' PTS.snd.fst' (PTS.const 4)).and' (PTS.eq' PTS.snd.snd'.fst'
      PTS.snd.snd'.snd')).not'
  exact (PTS.eq' (l.comp pts_classCount) (PTS.length' l)).and' (pts_allB PTS.ident links)

end HasseJump.Clique.Search.Coded
