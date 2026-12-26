import MathProofs.HasseJump.BinaryBounds
import MathProofs.HasseJump.PrefixRank

/-! # Ranking and unranking with a binary lower endpoint

The count routine takes decisions in chronological order. Each step asks
only for the zero child. Moving right adds its count to the lower endpoint.
The index stays fixed, even when a branch has no completions.
-/

namespace HasseJump.BinaryIndex
open Binary (Word value)
open PrefixRank (Decisions)

abbrev Cursor := Word × Word

def leBits (a b : Word) : Bool := (Binary.scan a b (Binary.width a b)).2.2

theorem leBits_iff (a b : Word) : leBits a b = true ↔ value a ≤ value b := by
  unfold leBits
  simpa only [Binary.low,Binary.width,List.take_of_length_le (le_max_left a.length b.length),
    List.take_of_length_le (le_max_right a.length b.length)] using
    Binary.scan_le a b (Binary.width a b)

/-- In seek mode the argument is a binary index. In rank mode it is the
decision vector, read in question order. The second field is always binary. -/
def move (seek : Bool) (arg : Word) (s : Cursor) (z : Word) : Cursor :=
  let edge := Binary.add s.2 z
  let b := bif seek then leBits edge arg else arg.getD s.1.length false
  (s.1 ++ [b], bif b then edge else s.2)

def step (ask : Word → Word) (seek : Bool) (arg : Word) (s : Cursor) (_ : ℕ) : Cursor :=
  move seek arg s (ask (s.1 ++ [false]))

def run (ask : Word → Word) (m : ℕ) (seek : Bool) (arg : Word) : Cursor :=
  (List.range m).foldl (step ask seek arg) ([],[])

variable {E : Type} {ask : Word → Word} {count : Decisions E → ℕ}

/-- The list interface to a count routine. Only prefixes of the key list are used. -/
def Answers (ask : Word → Word) (keys : List E) (count : Decisions E → ℕ) : Prop :=
  ∀ w : Word, w.length ≤ keys.length → value (ask w) = count (keys.zip w).reverse

private def Rest (ask : Word → Word) (es : List E) (count : Decisions E → ℕ)
    (p : Word) (d : Decisions E) : Prop :=
  ∀ w : Word, w.length ≤ es.length →
    value (ask (p ++ w)) = count ((es.zip w).reverse ++ d)

private theorem Rest.start {es : List E} (h : Answers ask es count) :
    Rest ask es count [] [] := by
  intro w hw
  simpa only [List.nil_append,List.append_nil] using h w hw

variable {e : E} {es : List E} {p : Word} {d : Decisions E}

private theorem Rest.zero (h : Rest ask (e :: es) count p d) :
    value (ask (p ++ [false])) = count ((e,false) :: d) := by
  simpa using h [false] (by simp)

private theorem Rest.next (h : Rest ask (e :: es) count p d) (b : Bool) :
    Rest ask es count (p ++ [b]) ((e,b) :: d) := by
  intro w hw
  simpa only [List.zip_cons_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    using h (b :: w) (Nat.succ_le_succ hw)

private theorem seek_walk (arg : Word) (es : List E) (ticks : List ℕ)
    (len : ticks.length = es.length) (p lo : Word) (d : Decisions E)
    (h : Rest ask es count p d) (below : value lo ≤ value arg) :
    (ticks.foldl (step ask true arg) (p,lo)).1 =
      p ++ PrefixRank.unrank count es d (value arg - value lo) := by
  induction es generalizing ticks p lo d with
  | nil =>
    have empty : ticks = [] := List.length_eq_zero_iff.mp len
    rw [empty,List.foldl_nil,PrefixRank.unrank,List.append_nil]
  | cons e es ih =>
    cases ticks with
    | nil => simp at len
    | cons k ks =>
      have tail : ks.length = es.length := Nat.succ.inj len
      let edge := Binary.add lo (ask (p ++ [false]))
      have val : value edge = value lo + count ((e,false) :: d) :=
        (Binary.value_add _ _).trans (congrArg (value lo + ·) h.zero)
      rw [List.foldl_cons,PrefixRank.unrank]
      by_cases left : value arg - value lo < count ((e,false) :: d)
      · have b : leBits edge arg = false := by
          apply Bool.eq_false_iff.mpr
          intro a
          have := (leBits_iff _ _).mp a
          omega
        have take : step ask true arg (p,lo) k = (p ++ [false],lo) := by
          change (p ++ [leBits edge arg], bif leBits edge arg then edge else lo) = _
          simp [b]
        rw [take,ih ks tail _ _ _ (h.next false) below]
        simp only [ite_eq_left left,List.append_assoc,List.singleton_append]
      · have ge : value edge ≤ value arg := by omega
        have b := (leBits_iff _ _).mpr ge
        have take : step ask true arg (p,lo) k = (p ++ [true],edge) := by
          change (p ++ [leBits edge arg], bif leBits edge arg then edge else lo) = _
          simp [b]
        rw [take,ih ks tail _ _ _ (h.next true) ge]
        simp only [ite_eq_right left,List.append_assoc,List.singleton_append,val,Nat.sub_sub]

private theorem rank_walk {A : Type} (bit : E → A → Bool) (x : A) (es : List E)
    (ticks : List ℕ) (len : ticks.length = es.length) (p lo : Word) (d : Decisions E)
    (h : Rest ask es count p d) :
    value (ticks.foldl (step ask false (p ++ es.map (fun e => bit e x))) (p,lo)).2 =
      value lo + PrefixRank.rank bit count x es d := by
  induction es generalizing ticks p lo d with
  | nil =>
    have empty : ticks = [] := List.length_eq_zero_iff.mp len
    rw [empty,List.foldl_nil,PrefixRank.rank,Nat.add_zero]
  | cons e es ih =>
    cases ticks with
    | nil => simp at len
    | cons k ks =>
      have tail : ks.length = es.length := Nat.succ.inj len
      let rest := es.map (fun a => bit a x)
      let arg := p ++ (bit e x :: rest)
      have read : arg.getD p.length false = bit e x := by
        simp [arg,List.getD,List.getElem?_append_right le_rfl]
      let edge := Binary.add lo (ask (p ++ [false]))
      have take : step ask false arg (p,lo) k =
          (p ++ [bit e x],bif bit e x then edge else lo) := by
        change (p ++ [arg.getD p.length false],bif arg.getD p.length false then edge else lo) = _
        rw [read]
      have same : arg = (p ++ [bit e x]) ++ rest := by simp [arg]
      change value ((k :: ks).foldl (step ask false arg) (p,lo)).2 = _
      rw [List.foldl_cons,take,same,ih ks tail _ _ _ (h.next (bit e x)),PrefixRank.rank]
      have val : value edge = value lo + count ((e,false) :: d) :=
        (Binary.value_add _ _).trans (congrArg (value lo + ·) h.zero)
      cases bit e x <;> simp [val,Nat.add_assoc]

/-- Agreement holds on arbitrary binary inputs, including high zero padding.
A family member is guaranteed only for an in-range index. -/
theorem seek_eq (h : Answers ask es count) (i : Word) :
    (run ask es.length true i).1 = PrefixRank.unrank count es [] (value i) := by
  simpa [run,Binary.value] using
    seek_walk i es (List.range es.length) (List.length_range _) [] [] [] (Rest.start h)
      (Nat.zero_le _)

theorem rank_eq {A : Type} (bit : E → A → Bool) (x : A) (h : Answers ask es count) :
    value (run ask es.length false (es.map fun e => bit e x)).2 =
      PrefixRank.rank bit count x es [] := by
  simpa [run,Binary.value] using
    rank_walk bit x es (List.range es.length) (List.length_range _) [] [] [] (Rest.start h)

end HasseJump.BinaryIndex
