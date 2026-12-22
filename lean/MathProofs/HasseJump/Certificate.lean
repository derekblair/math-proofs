import MathProofs.HasseJump.Validation
import MathProofs.HasseJump.Preprocess

/-! # A list encoding of schedule validation
Parent entries are zero for roots and one plus the parent index otherwise. -/
namespace HasseJump.Certificate
open HasseTreedepth Param
abbrev Input := PosetCode × List ℕ × Schedule ℕ

def scan (r : List ℕ) (s : ℕ × Bool) (i : ℕ) :=
  (i+1, s.2 && decide (r.getD i 0 = s.1))

def chain (r : List ℕ) (x : ℕ) (l : List ℕ) :=
  (scan r (l.foldl (scan r) (0,true)) x).2

def names (s : Schedule ℕ) := s.map Prod.fst

def has (s : Schedule ℕ) (x y : ℕ) :=
  decide (y = x) || s.any fun q => decide (q.1 = x) && q.2.any fun z => decide (z = y)

def once (s : Schedule ℕ) (x : ℕ) :=
  decide (((names s).filter fun z => decide (z = x)).length = 1)

def rows (r : List ℕ) (s : Schedule ℕ) :=
  s.all fun q => chain r q.1 q.2 &&
    q.2.all fun y => decide ((names s).idxOf q.1 < (names s).idxOf y)

def test (q : Input) :=
  let l := List.range q.1.N
  let s := q.2.2
  l.all (once s) && rows q.2.1 s &&
    l.all fun x => l.all fun y =>
      !entry (coverRows q.1) x y || has s x y || has s y x

variable {n : ℕ}
def ptr (p : Fin n → Option (Fin n)) (x : Fin n) :=
  ((p x).map fun y => y.val + 1).getD 0

def encode (p : Fin n → Option (Fin n)) := (List.finRange n).map (ptr p)

theorem chain_eq (p : Fin n → Option (Fin n)) (x : Fin n) (l : List (Fin n)) :
    chain (encode p) x (l.map Fin.val) = checkParents p x l.reverse := by
  have rd (a : Fin n) : (encode p).getD a 0 = ptr p a := by
    rw [encode,getD_of_lt _ (by simp)]
    simp
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    simp only [chain,List.map_nil,List.foldl_nil,scan,rd,List.reverse_nil,checkParents]
    unfold ptr
    cases p x <;> simp
  | append_singleton l y ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,checkParents,← ih]
    have e : decide ((encode p).getD x 0 = y.val+1) = decide (p x = some y) := by
      rw [rd,ptr]
      cases p x <;> simp [Fin.ext_iff]
    simp only [chain,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,scan,e,Bool.and_comm]

theorem idx (l : List (Fin n)) (x : Fin n) : (l.map Fin.val).idxOf x.val = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : y = x
    · subst y; simp
    · rw [List.map_cons,List.idxOf_cons_ne _ (mt Fin.ext h),List.idxOf_cons_ne _ h,ih]

theorem test_eq (P : PosetCode) (p : Fin P.N → Option (Fin P.N)) (S : Schedule (Fin P.N)) :
    test (P,encode p,mapS Fin.val S) = validate p S (coversB P.rel) := by
  have rangeEq : (List.finRange P.N).map Fin.val = List.range P.N := by
    apply List.ext_getElem <;> simp
  have nm : names (mapS Fin.val S) = (S.map Prod.fst).map Fin.val := by
    simp [names,mapS,Function.comp_def]
  have one (x : Fin P.N) : once (mapS Fin.val S) x = true ↔
      (S.map Prod.fst).count x = 1 := by
    rw [once,nm,List.filter_map,List.length_map,List.count_eq_length_filter]
    simp [Function.comp_def,Fin.val_inj,show (fun y => y == x) = (fun y => decide (y = x)) from funext fun _ => Bool.eq_iff_iff.mpr (by simp)]
  have listed (x y : Fin P.N) : has (mapS Fin.val S) x y = true ↔
      listedAncestor S x y = true := by
    simp [has,mapS,listedAncestor,Fin.val_inj]
  have occ (l : List (Fin P.N)) : (∀ x, l.count x = 1) ↔ l.Nodup ∧ ∀ x, x ∈ l := by
    simp only [List.nodup_iff_count_le_one, ← List.count_pos_iff]
    exact ⟨fun h => ⟨fun x => (h x).le, fun x => by rw [h]; decide⟩,
      fun h x => le_antisymm (h.1 x) (h.2 x)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [test,← rangeEq,List.all_map,Function.comp_def,List.all_eq_true,
    List.mem_finRange,forall_const,one,occ,rows,nm,validate,checkSchedule,
    Bool.and_eq_true, Bool.or_eq_true,Bool.not_eq_true',entry_coverRows,listed,
    decide_eq_true_eq]
  simp only [mapS,List.forall_mem_map,chain_eq,idx,forall_and]
  simp only [Bool.eq_false_iff,imp_iff_not_or,or_assoc,and_assoc,and_left_comm,and_comm]
end HasseJump.Certificate
