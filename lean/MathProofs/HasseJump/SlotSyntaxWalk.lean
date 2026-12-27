import MathProofs.HasseJump.SlotSyntaxEvaluation

/-! # Both directions of indexing and optimal vertex output from a named tape -/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Binary (Word)

/-- The first bit requests the optimum in place of the specified degree. -/
abbrev Column := Bool × ℕ

/-- Source expression, column, seek/rank bit, and index or slot word. -/
abbrev Query := Source × Column × Bool × Word

def read (q : Results × Column) :=
  let j := bif q.2.1 then Extrema.Program.top (corner q.1.2.2.2) else q.2.2
  CountWord.block (2*q.1.1+1) j (extract q.1)

def reply (solve : Solver) (q : Query × Word) :=
  read (results solve (q.1.1,q.2),q.1.2.1)

def walk (solve : Solver) (q : Query) : BinaryIndex.Cursor :=
  BinaryIndex.run (fun w => reply solve (q,w)) (2*q.1.2.1) q.2.2.1 q.2.2.2

def optimal (solve : Solver) (q : PosetCode × Source × Word) :=
  let result := walk solve (q.2.1,(true,0),true,q.2.2)
  Machine.vertices (q.1,result.1)

theorem reply_length (solve : Solver) (q : Query) (w : Word) :
    (reply solve (q,w)).length = 2*q.1.2.1+1 :=
  CountWord.block_length _ _ _

variable {solve : Solver} {k : ℕ} {P : Poset} {t : Term (Fin P.code.N) (Fin k)}

noncomputable def degree {n : ℕ} (u : Term (Fin n) (Fin k)) (c : Column) :=
  bif c.1 then Extrema.best u else c.2

private theorem degree_le (c : Column) (hc : c.2 ≤ P.code.N) :
    degree t c ≤ P.code.N := by
  unfold degree
  cases c.1 with
  | false => exact hc
  | true =>
    change Extrema.best t ≤ P.code.N
    unfold Extrema.best
    apply Finset.sup_le
    intro i hi
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Fintype.card_fin] at lt
    exact Nat.le_of_lt_succ lt

theorem reply_eq (ok : Correct solve) (h : t.Presents true (Covers P.code.rel))
    (c : Column) (hc : c.2 ≤ P.code.N) (seek : Bool) (arg w : Word) :
    reply solve ((source t,c,seek,arg),w) = Machine.reply t (degree t c) w := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have pres : t.Presents true (fun x y => coversB P.code.rel x y = true) :=
    ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true P.code.rel).symm⟩
  have best : Extrema.Program.top (corner (results solve (source t,w)).2.2.2) =
      Extrema.best t := corner_best ok pres d hd w
  rw [← Packed.readColumn_eq h (degree_le (t := t) c hc) w]
  change CountWord.block (2*P.code.N+1)
    (bif c.1 then Extrema.Program.top (corner (results solve (source t,w)).2.2.2) else c.2)
    (extract (results solve (source t,w))) = _
  rw [best,extract_eq ok pres d hd]
  simp only [degree,Packed.readColumn,Packed.column,Packed.prepare_card,Fintype.card_fin,
    prefixRequest]

theorem walk_eq (ok : Correct solve) (h : t.Presents true (Covers P.code.rel))
    (c : Column) (hc : c.2 ≤ P.code.N) (seek : Bool) (arg : Word) :
    walk solve (source t,c,seek,arg) =
      BinaryIndex.run (Machine.reply t (degree t c)) (2*P.code.N) seek arg := by
  exact congrArg (fun f => BinaryIndex.run f (2*P.code.N) seek arg)
    (funext (reply_eq ok h c hc seek arg))

theorem roundtrip (ok : Correct solve) (h : t.Presents true (Covers P.code.rel))
    {j : ℕ} (hj : j ≤ P.code.N) {S : Fin P.code.N → Fin P.code.N → Bool}
    (mem : S ∈ atSize (coversB P.code.rel) j) :
    let bits := (questions (List.finRange P.code.N)).map fun q => bit q S
    let i := (walk solve (source t,(false,j),false,bits)).2
    Binary.value i < query t j [] ∧
      Machine.relation P.code.N (Machine.run (P.code,
        (walk solve (source t,(false,j),true,i)).1)) = S := by
  dsimp only
  rw [walk_eq ok h (false,j) hj false,walk_eq ok h (false,j) hj true]
  exact Machine.rank_roundtrip h mem

theorem optimal_correct (ok : Correct solve) (h : t.Presents true (Covers P.code.rel))
    {i : Word} (hi : Binary.value i < query t (Extrema.best t) []) :
    ∃ w ∈ minJumpExts (R := P.code.rel) Finset.univ,
      optimal solve (P.code,source t,i) = w.map Fin.val ∧
      ∀ x y, subsetAt (List.finRange P.code.N) t (Extrema.best t) (Binary.value i) x y = true →
        selOf P.code.rel (posUnder w) x y = true := by
  have eq : optimal solve (P.code,source t,i) =
      Machine.indexedVertices P.code t (Extrema.best t) i :=
    congrArg (fun r : BinaryIndex.Cursor => Machine.vertices (P.code,r.1))
      (walk_eq ok h (true,0) (Nat.zero_le _) true i)
  rw [eq]
  exact Machine.indexed_optimal h hi

end HasseJump.Clique.Slots.Syntax
