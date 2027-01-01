import MathProofs.DyadicRank.StoredFastLoopTape

/-! A separate word trace for the sorted column pass. Requests name
logical arrays and offsets. The two reads of a key in the hit loop
serve the quotient comparison and the remainder extraction. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access

inductive Site where
  | key (p : ℕ)
  | pool (i : ℕ)
  | mat (k : ℕ)
  | sampleCell (i : ℕ)
  | idSlot (r : ℕ)
  | record (k : ℕ)

inductive Action where
  | rd (s : Site)
  | wr (s : Site)

open Site Action

def hits (a p : ℕ) (c : List ℕ) :=
  c.zipIdx.flatMap fun (k,i) =>
    [rd (key (p+i)),rd (key (p+i))] ++
    (List.range a).flatMap fun x =>
      [rd (sampleCell x),rd (mat (x*a+k%a)),wr (sampleCell x)]

def load (a p : ℕ) (c : List ℕ) (cs : List (List ℕ)) :=
  [rd (key p)] ++ (List.range a).map (fun x => wr (sampleCell x)) ++
    hits a p c ++ if cs.isEmpty then [] else [rd (key (p+c.length))]

def save (a r i : ℕ) :=
  let b := r*(a+1)
  [rd (Site.pool i),wr (idSlot r),wr (record b),rd (sampleCell i)] ++
    ((List.range a).flatMap fun y => [rd (mat (i*a+y)),wr (record (b+1+y))]) ++
    (List.range a).flatMap fun x => (List.range a).flatMap fun y =>
      [rd (mat (x*a+y)),rd (sampleCell x),rd (record (b+1+y)),wr (mat (x*a+y))]

def seek (k : ℕ) := (List.range k).map fun i => rd (sampleCell i)

def trace (q a : ℕ) : List (List ℕ) → Array ℕ → ℕ → ℕ → List Action
  | [], _, _, _ => []
  | c :: cs, m, p, r =>
    let v := sample q a m c
    let h := load a p c cs
    match (List.range a).find? (fun i => cell v i != 0) with
    | none => h ++ seek a ++ trace q a cs m (p+c.length) r
    | some i => h ++ seek (i+1) ++ save a r i ++
        trace q a cs (update q a m v i) (p+c.length) (r+1)

theorem fixed {α : Type} (l : List α) (f : α → List Action) (k : ℕ)
    (h : ∀ x, (f x).length = k) : (l.flatMap f).length = k*l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem hits_length (a p : ℕ) (c : List ℕ) :
    (hits a p c).length = (2+3*a)*c.length := by
  unfold hits
  conv => rhs; rw [← List.length_zipIdx (l := c) (i := 0)]
  apply fixed
  rintro ⟨k,i⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  congr 1
  rw [fixed _ _ 3 (fun _ => rfl),List.length_range]

theorem save_length (a r i : ℕ) :
    (save a r i).length = 4+2*a+4*a*a := by
  simp only [save,List.length_append,List.length_cons,List.length_nil]
  rw [fixed _ _ 2 (fun _ => rfl),fixed _ _ (4*a) (fun _ => by
    rw [fixed _ _ 4 (fun _ => rfl),List.length_range]),List.length_range]

end DyadicRank.StoredBit.FastLoop.Pivot.Access
