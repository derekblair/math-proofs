import MathProofs.HasseJump.AnnotationProgram

/-! # One memory image per histogram and two inverse binary walks -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open Binary (Word value)
open CountProgram (Plan Line line memory)
open CountProgram.Builder (relative)
open CountProgram.Guarded (strip)
open PrefixRank

def columns (q : Packet) (w : Word) (js : List ℕ) : List Word :=
  let p := strip w q.2.1
  let bank := memory (q.1+1) p
  js.map fun j =>
    line (q.1+1) bank (relative p (selectCells (decide (w.length ≤ q.1)) j q.2.2))

theorem columns_eq (q : Packet) (w : Word) (js : List ℕ) :
    columns q w js = js.map fun j => ask q j w := rfl

variable {V K : Type} [DecidableEq K] [Fintype K] [DecidableEq V] [Fintype V]
  {ks : List K} {t : Term V K} {D : V → V → Prop} {lt : V → V → Prop}
  [DecidableRel lt] [IsStrictOrder V lt]

theorem columns_spec (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (w : Word) (js : List ℕ) :
    (columns (prepare ks t) w js).map value =
      js.map fun j => (Counter.family ks t lt w j).card := by
  simp only [columns_eq,List.map_map,Function.comp_def,ask_eq all,count_eq term reach all]

theorem answers_spec (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    BinaryIndex.Answers (ask (prepare ks t) j) (questions ks t)
      (fun d => (fiber id (Counter.family ks t lt [] j) d).card) := by
  intro w hw
  rw [ask_eq all,count_spec all,← Counter.reply_correct term reach all j w hw,
    Counter.reply,Slots.Machine.value_digits _ _ (Counter.count_bound term reach all w j)]

theorem inverse (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    let q := prepare ks t
    let rank := fun S => (index q j false (answers ks t S)).2
    let seek := fun i => (index q j true i).1
    let s := Counter.family ks t lt [] j
    (∀ S ∈ s, value (rank S) < s.card ∧ seek (rank S) = answers ks t S) ∧
    ∀ i, value i < s.card → ∃ S ∈ s, value (rank S) = value i ∧ seek i = answers ks t S := by
  let s := Counter.family ks t lt [] j
  let q := prepare ks t
  let c := fun d => (fiber id s d).card
  have width : q.1 = (questions ks t).length :=
    (table_matches all t).width.trans (Counter.width_eq ks t)
  have ans := answers_spec term reach all j
  have seek (i : Word) :
      (index q j true i).1 = unrank c (questions ks t) [] (value i) := by
    rw [index,width]
    exact BinaryIndex.seek_eq ans i
  have rank (S : V → V → Bool) :
      value (index q j false (answers ks t S)).2 =
        PrefixRank.rank id c S (questions ks t) [] := by
    rw [index,width]
    exact BinaryIndex.rank_eq id S ans
  have sep : Separates ((questions ks t).map id) s := by
    classical
    rw [List.map_id]
    exact questions_separate all (covers_arc reach) (fun x y e => (reach x y).mpr (.single e))
      term s (fun _ h => (Finset.mem_filter.mp h).2.1)
  have total : s.card = c [] := congrArg Finset.card (fiber_nil id s).symm
  obtain ⟨forward,back⟩ := PrefixRank.inverse id s c (fun _ => rfl) (questions ks t) sep
  dsimp only
  rw [total]
  constructor
  · intro S mem
    rw [seek,rank]
    exact forward S mem
  · intro i hi
    obtain ⟨S,mem,eq,bits⟩ := back (value i) hi
    exact ⟨S,mem,(rank S).trans eq,(seek i).trans bits⟩

end HasseJump.Clique.Verifier.Sparse.Circuit
