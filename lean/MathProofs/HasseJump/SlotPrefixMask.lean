import MathProofs.HasseJump.SlotPackedIndex

/-! # Reading the two slot masks directly from a chronological prefix

Each question occurs once. A short word leaves the missing slots
unmarked, and digits beyond the last question never enter either mask.
-/
namespace HasseJump.Clique.Slots.Syntax
open Binary (Word)
open HasseTreedepth Param

def prefixRequest (n : ℕ) (w : Word) : Request (Fin n) :=
  ((questions (List.finRange n)).zip w).reverse

def hit (w : Word) (x : ℕ) (d b : Bool) : Bool :=
  let i := x*2 + d.toNat
  decide (i < w.length) && decide (w.getD i false = b)

def dimension (n : ℕ) (w : Word) (b : Bool) : ℕ :=
  ((questions (List.range n)).filter fun q => hit w q.1 q.2 b).length

private theorem left_mem {A : Type} {x : A} {b : Bool} {xs : List A} {w : Word}
    (h : (x,b) ∈ xs.zip w) : x ∈ xs := by
  induction xs generalizing w with
  | nil => simp at h
  | cons y ys ih =>
    cases w with
    | nil => simp at h
    | cons c w =>
      rw [List.zip_cons_cons,List.mem_cons] at h
      rcases h with e | m
      · exact List.mem_cons.mpr (.inl (congrArg Prod.fst e))
      · exact List.mem_cons_of_mem _ (ih (w := w) m)

private theorem zip_at {A : Type} [BEq A] [LawfulBEq A] (x : A) (b : Bool)
    (xs : List A) (nd : xs.Nodup) (mem : x ∈ xs) (w : Word) :
    (x,b) ∈ xs.zip w ↔ xs.idxOf x < w.length ∧ w.getD (xs.idxOf x) false = b := by
  induction xs generalizing w with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases w with
    | nil => simp
    | cons c w =>
      rw [List.zip_cons_cons,List.mem_cons]
      by_cases e : y = x
      · subst y
        have no : (x,b) ∉ ys.zip w := fun h => fresh (left_mem h)
        rw [or_iff_left no,List.idxOf_cons_self,List.getD_cons_zero]
        simp [eq_comm]
      · have ne : (x,b) ≠ (y,c) := fun h => e (congrArg Prod.fst h.symm)
        rw [or_iff_right ne,List.idxOf_cons_ne _ e,List.getD_cons_succ,
          List.length_cons,Nat.succ_lt_succ_iff]
        exact ih (w := w) tail ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

theorem hit_iff {n : ℕ} (w : Word) (x : Fin n) (d b : Bool) :
    hit w x.val d b = true ↔ (x,d) ∈ marks (prefixRequest n w) b := by
  have nd : (questions (List.finRange n)).Nodup :=
    (List.nodup_finRange n).product (by decide : [false,true].Nodup)
  have mem : (x,d) ∈ questions (List.finRange n) := questions_mem (by simp) _
  rw [mem_marks,prefixRequest,List.mem_reverse,zip_at _ _ _ nd mem,Machine.question_index]
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq]

theorem prefix_disjoint (n : ℕ) (w : Word) :
    Disjoint (marks (prefixRequest n w) false) (marks (prefixRequest n w) true) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,d⟩ a b
  rw [← hit_iff] at a b
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at a b
  exact Bool.noConfusion (a.2.symm.trans b.2)

theorem dimension_eq (n : ℕ) (w : Word) (b : Bool) :
    dimension n w b = (marks (prefixRequest n w) b).card := by
  have nd : (questions (List.range n)).Nodup :=
    List.nodup_range.product (by decide : [false,true].Nodup)
  have both (d : Bool) : d ∈ [false,true] := by cases d <;> simp
  unfold dimension
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  symm
  refine Finset.card_bij (fun q _ => (q.1.val,q.2)) ?_ ?_ ?_
  · rintro ⟨x,d⟩ h
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨List.mem_range.mpr x.isLt,both d⟩,(hit_iff w x d b).mpr h⟩)
  · intro q _ r _ e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd ℕ Bool) e)
  · rintro ⟨i,d⟩ h
    obtain ⟨mem,yes⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    have hi : i < n := List.mem_range.mp (List.mem_product.mp mem).1
    exact ⟨(⟨i,hi⟩,d),(hit_iff w ⟨i,hi⟩ d b).mp yes,rfl⟩

theorem pts_hit {M : CostModel} :
    PTS M fun q : Word × ℕ × Bool × Bool => hit q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have x : PTS M fun q : Word × ℕ × Bool × Bool => q.2.1 := PTS.snd.fst'
  have d : PTS M fun q : Word × ℕ × Bool × Bool => q.2.2.1.toNat :=
    (PTS.cond' PTS.snd.snd'.fst' (PTS.const 1) (PTS.const 0)).of_eq
      fun q => by cases q.2.2.1 <;> rfl
  have i := (x.mul (PTS.const 2)).add d
  have digit := PTS.getD' PTS.fst i false
  have eq : PTS M fun q : Word × ℕ × Bool × Bool =>
      decide (q.1.getD (q.2.1*2+q.2.2.1.toNat) false = q.2.2.2) :=
    (PTS.cond' PTS.snd.snd'.snd' digit digit.not').of_eq fun q => by
      cases q.2.2.2 <;> cases q.1.getD (q.2.1*2+q.2.2.1.toNat) false <;> rfl
  exact (PTS.lt' i (PTS.length' PTS.fst)).and' eq

theorem pts_dimension {M : CostModel} :
    PTS M fun q : ℕ × Word × Bool => dimension q.1 q.2.1 q.2.2 := by
  have slots : PTS M fun q : ℕ × Word × Bool => questions (List.range q.1) :=
    PTS.product' (PTS.range' PTS.fst) (PTS.const [false,true])
  have args : PTS M fun q : (ℕ × Word × Bool) × (ℕ × Bool) =>
      (q.1.2.1,q.2.1,q.2.2,q.1.2.2) :=
    PTS.fst.snd'.fst'.pair (PTS.snd.fst'.pair (PTS.snd.snd'.pair PTS.fst.snd'.snd'))
  exact PTS.length' (PTS.filter₂
    (P := fun (q : ℕ × Word × Bool) (p : ℕ × Bool) => hit q.2.1 p.1 p.2 q.2.2)
    slots (args.comp pts_hit))

end HasseJump.Clique.Slots.Syntax
