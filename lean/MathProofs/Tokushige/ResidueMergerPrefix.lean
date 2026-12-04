import Init.Omega
namespace TokushigeResidue
def places : List Nat := [0,1,2,3,4,5,6,7,8]
def colors : List Nat := [0,1,2]
def digit (x i : Nat) : Nat := x / (3^i) % 3
def active (r : Nat) : List (Nat × Nat) :=
  (places.map (fun i => (i,digit r i))).filter (fun e => e.2 != 0)
def signature (row i : Nat) : Nat := if row == 0 then 0 else if row == 1 then i / 3 else i % 3
def terms (row col : Nat) (slots : List (Nat × Nat × Nat)) : Nat :=
  slots.foldl (fun acc (i,d,p) =>
    acc + ((List.range d).filter (fun k => (p+k+3-signature row i)%3 == col)).length) 0
def good (tight : Bool) (h : Nat) (slots : List (Nat × Nat × Nat)) : Bool :=
  colors.all (fun row => colors.all (fun col =>
    let t := if row == 2 && !tight then 2 else 1
    let x := terms row col slots
    decide (h+1 ≤ x+t) && decide (x ≤ h+t)))
def search (tight : Bool) (h : Nat) (pending : List (Nat × Nat))
    (slots : List (Nat × Nat × Nat)) : Bool :=
  match pending with
  | [] => good tight h slots
  | (i,d)::rest => colors.any (fun p => search tight h rest ((i,d,p)::slots))
def exceptions : List Nat :=
  [60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176]
def check (r : Nat) : Bool :=
  let xs := active r
  let n := xs.foldl (fun h e => h+e.2) 0
  if n%3 == 1 then
    let h := (n-1)/3
    search false h xs [] && (search true h xs [] == !exceptions.contains r)
  else !exceptions.contains r
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def shard (q : Nat) : Bool := (List.range 81).all (fun i => check (81*q+i))

def planned : List (Nat × Nat) → List (Nat × Nat × Nat) → Prop
  | [], [] => True
  | (i,d)::xs, (j,e,p)::ys => i=j ∧ d=e ∧ p<3 ∧ planned xs ys
  | _, _ => False
theorem search_spec (t : Bool) (h : Nat) (todo : List (Nat × Nat))
    (old : List (Nat × Nat × Nat)) :
    search t h todo old = true ↔
      ∃ out, planned todo out ∧ good t h (out.reverse ++ old)=true := by
  induction todo generalizing old with
  | nil =>
      constructor
      · intro hg
        exact ⟨[], trivial, hg⟩
      · rintro ⟨out, hp, hg⟩
        cases out with
        | nil => exact hg
        | cons a rest => contradiction
  | cons a rest ih =>
      rcases a with ⟨i,d⟩
      constructor
      · intro ht
        change colors.any (fun p => search t h rest ((i,d,p)::old)) = true at ht
        rcases List.any_eq_true.mp ht with ⟨p,hp,hs⟩
        have hp' : p<3 := by
          simp [colors] at hp
          omega
        obtain ⟨out, ho, hg⟩ := (ih _).mp hs
        exact ⟨(i,d,p)::out, ⟨rfl,rfl,hp',ho⟩,
          by simpa [List.reverse_cons,List.append_assoc] using hg⟩
      · rintro ⟨out, hp, hg⟩
        cases out with
        | nil => contradiction
        | cons a ys =>
          rcases a with ⟨j,e,p⟩
          rcases hp with ⟨rfl,rfl,hp,ho⟩
          change colors.any (fun p => search t h rest ((i,d,p)::old)) = true
          apply List.any_eq_true.mpr
          refine ⟨p, ?_, (ih _).mpr ⟨ys,ho,?_⟩⟩
          · simp [colors]; omega
          · simpa [List.reverse_cons,List.append_assoc] using hg
#print axioms search_spec

def planFrom (w : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  xs.map (fun (i,d) => (i,d,digit w i))
theorem planFrom_spec (w : Nat) (xs : List (Nat × Nat)) : planned xs (planFrom w xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    rcases a with ⟨i,d⟩
    exact ⟨rfl,rfl,Nat.mod_lt _ (by decide),ih⟩
theorem givesSearch (t : Bool) (h : Nat) (xs : List (Nat × Nat)) (w : Nat)
    (H : good t h (planFrom w xs).reverse = true) :
    search t h xs [] = true := by
  apply (search_spec t h xs []).mpr
  exact ⟨planFrom w xs,planFrom_spec _ _,by simpa using H⟩
def fast (r w z : Nat) : Bool :=
  let xs := active r
  let n := xs.foldl (fun h e => h+e.2) 0
  if n%3 == 1 then
    let h := (n-1)/3
    good false h (planFrom w xs).reverse &&
      (if exceptions.contains r then !search true h xs [] else good true h (planFrom z xs).reverse)
  else !exceptions.contains r
theorem fast_sound (r w z : Nat) (H : fast r w z = true) : check r = true := by
  by_cases hn : ((active r).foldl (fun h e => h+e.2) 0) % 3 = 1
  · simp [fast, hn] at H
    simp [check, hn]
    obtain ⟨h1,h2⟩ := H
    refine ⟨givesSearch _ _ _ _ h1, ?_⟩
    by_cases he : r ∈ exceptions
    · simpa [he] using h2
    · have hx := givesSearch true _ _ _ (by simpa [he] using h2)
      simp [he] at *
      exact hx
  · simpa [check,hn] using (show !exceptions.contains r = true by simpa [fast,hn] using H)
private def w0 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 18, 0, 18, 0, 0, 0, 9, 0, 9, 0, 9, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 48, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 75, 0, 0, 54, 0, 57, 0, 54, 0, 0, 0, 63, 0, 63, 0, 0, 0, 0, 72, 54, 0, 0, 0, 0, 63, 0, 57, 0]
private def z0 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 18, 0, 12, 0, 0, 0, 9, 0, 6, 0, 18, 0, 0, 0, 0, 0, 0, 0, 60, 0, 57, 0, 0, 0, 72, 0, 15, 0, 45, 0, 0, 0, 36, 0, 36, 0, 0, 0, 0, 15, 0, 0, 54, 0, 33, 0, 0, 0, 0, 0, 45, 0, 45, 0, 0, 0, 0, 69, 54, 0, 0, 0, 0, 60, 0, 57, 0]
private theorem sf0 : (List.range 81).all (fun j => fast (81*0+j) (w0[j]?.getD 0) (z0[j]?.getD 0)) = true := by decide
private theorem s0 : shard 0 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf0) j hj)
private def w1 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 21, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 21, 0, 0, 162, 0, 165, 0, 162, 0, 0, 0, 171, 0, 171, 0, 0, 0, 0, 180, 162, 0, 0, 0, 0, 171, 0, 171, 0, 0, 162, 0, 162, 0, 0, 0, 0, 30, 162, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 171, 0, 171, 0, 171, 0, 0]
private def z1 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 15, 0, 180, 0, 0, 0, 171, 0, 171, 0, 0, 0, 0, 15, 0, 0, 54, 0, 141, 0, 162, 0, 0, 0, 171, 0, 171, 0, 0, 0, 0, 57, 162, 0, 0, 0, 0, 171, 0, 57, 0, 0, 27, 0, 162, 0, 0, 0, 0, 30, 135, 0, 0, 0, 0, 45, 0, 30, 0, 0, 0, 36, 0, 171, 0, 171, 0, 0]
private theorem sf1 : (List.range 81).all (fun j => fast (81*1+j) (w1[j]?.getD 0) (z1[j]?.getD 0)) = true := by decide
private theorem s1 : shard 1 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf1) j hj)
private def w2 : Array Nat := #[0, 0, 162, 0, 165, 0, 162, 0, 0, 0, 171, 0, 171, 0, 0, 0, 0, 180, 162, 0, 0, 0, 0, 171, 0, 171, 0, 0, 81, 0, 81, 0, 0, 0, 0, 192, 81, 0, 0, 0, 0, 99, 0, 207, 0, 0, 0, 90, 0, 90, 0, 90, 0, 0, 81, 0, 0, 0, 0, 168, 0, 165, 0, 0, 0, 180, 0, 183, 0, 99, 0, 0, 0, 90, 0, 90, 0, 0, 0, 0, 48]
private def z2 : Array Nat := #[0, 0, 162, 0, 165, 0, 162, 0, 0, 0, 171, 0, 99, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 171, 0, 165, 0, 0, 189, 0, 81, 0, 0, 0, 0, 57, 54, 0, 0, 0, 0, 207, 0, 207, 0, 0, 0, 198, 0, 198, 0, 198, 0, 0, 162, 0, 0, 0, 0, 33, 0, 30, 0, 0, 0, 45, 0, 210, 0, 180, 0, 0, 0, 171, 0, 90, 0, 0, 0, 0, 177]
private theorem sf2 : (List.range 81).all (fun j => fast (81*2+j) (w2[j]?.getD 0) (z2[j]?.getD 0)) = true := by decide
private theorem s2 : shard 2 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf2) j hj)
private def w3 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 21, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 264, 0, 0, 486, 0, 57, 0, 486, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 72, 486, 0, 0, 0, 0, 495, 0, 63, 0, 0, 486, 0, 486, 0, 0, 0, 0, 30, 486, 0, 0, 0, 0, 504, 0, 45, 0, 0, 0, 495, 0, 495, 0, 495, 0, 0]
private def z3 : Array Nat := #[0, 0, 0, 0, 0, 249, 0, 246, 0, 0, 0, 261, 0, 15, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 15, 0, 0, 54, 0, 57, 0, 54, 0, 0, 0, 63, 0, 531, 0, 0, 0, 0, 72, 486, 0, 0, 0, 0, 63, 0, 57, 0, 0, 27, 0, 486, 0, 0, 0, 0, 300, 297, 0, 0, 0, 0, 45, 0, 45, 0, 0, 0, 36, 0, 36, 0, 36, 0, 0]
private theorem sf3 : (List.range 81).all (fun j => fast (81*3+j) (w3[j]?.getD 0) (z3[j]?.getD 0)) = true := by decide
private theorem s3 : shard 3 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf3) j hj)
private def w4 : Array Nat := #[0, 0, 486, 0, 489, 0, 486, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 504, 486, 0, 0, 0, 0, 495, 0, 171, 0, 0, 405, 0, 567, 0, 0, 0, 0, 408, 567, 0, 0, 0, 0, 423, 0, 423, 0, 0, 0, 414, 0, 414, 0, 414, 0, 0, 486, 0, 0, 0, 0, 492, 0, 489, 0, 0, 0, 504, 0, 426, 0, 504, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 48]
private def z4 : Array Nat := #[0, 0, 486, 0, 411, 0, 162, 0, 0, 0, 171, 0, 423, 0, 0, 0, 0, 264, 486, 0, 0, 0, 0, 171, 0, 171, 0, 0, 405, 0, 405, 0, 0, 0, 0, 300, 405, 0, 0, 0, 0, 423, 0, 300, 0, 0, 0, 414, 0, 198, 0, 198, 0, 0, 486, 0, 0, 0, 0, 519, 0, 30, 0, 0, 0, 45, 0, 48, 0, 423, 0, 0, 0, 414, 0, 171, 0, 0, 0, 0, 291]
private theorem sf4 : (List.range 81).all (fun j => fast (81*4+j) (w4[j]?.getD 0) (z4[j]?.getD 0)) = true := by decide
private theorem s4 : shard 4 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf4) j hj)
private def w5 : Array Nat := #[0, 486, 0, 486, 0, 0, 0, 0, 489, 486, 0, 0, 0, 0, 504, 0, 99, 0, 0, 0, 495, 0, 90, 0, 90, 0, 0, 486, 0, 0, 0, 0, 492, 0, 327, 0, 0, 0, 342, 0, 426, 0, 99, 0, 0, 0, 90, 0, 90, 0, 0, 0, 0, 426, 0, 0, 648, 0, 651, 0, 648, 0, 0, 0, 657, 0, 657, 0, 0, 0, 0, 666, 648, 0, 0, 0, 0, 657, 0, 657, 0]
private def z5 : Array Nat := #[0, 405, 0, 81, 0, 0, 0, 0, 408, 486, 0, 0, 0, 0, 423, 0, 408, 0, 0, 0, 414, 0, 90, 0, 90, 0, 0, 324, 0, 0, 0, 0, 411, 0, 408, 0, 0, 0, 423, 0, 453, 0, 207, 0, 0, 0, 198, 0, 90, 0, 0, 0, 0, 318, 0, 0, 459, 0, 192, 0, 648, 0, 0, 0, 657, 0, 657, 0, 0, 0, 0, 207, 648, 0, 0, 0, 0, 657, 0, 198, 0]
private theorem sf5 : (List.range 81).all (fun j => fast (81*5+j) (w5[j]?.getD 0) (z5[j]?.getD 0)) = true := by decide
private theorem s5 : shard 5 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf5) j hj)
private def w6 : Array Nat := #[0, 0, 486, 0, 489, 0, 486, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 504, 486, 0, 0, 0, 0, 495, 0, 495, 0, 0, 243, 0, 243, 0, 0, 0, 0, 246, 243, 0, 0, 0, 0, 261, 0, 531, 0, 0, 0, 252, 0, 522, 0, 522, 0, 0, 243, 0, 0, 0, 0, 249, 0, 246, 0, 0, 0, 261, 0, 48, 0, 261, 0, 0, 0, 252, 0, 252, 0, 0, 0, 0, 48]
private def z6 : Array Nat := #[0, 0, 0, 0, 249, 0, 486, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 501, 486, 0, 0, 0, 0, 495, 0, 12, 0, 0, 54, 0, 513, 0, 0, 0, 0, 57, 243, 0, 0, 0, 0, 72, 0, 57, 0, 0, 0, 63, 0, 522, 0, 522, 0, 0, 243, 0, 0, 0, 0, 60, 0, 30, 0, 0, 0, 45, 0, 48, 0, 45, 0, 0, 0, 36, 0, 495, 0, 0, 0, 0, 258]
private theorem sf6 : (List.range 81).all (fun j => fast (81*6+j) (w6[j]?.getD 0) (z6[j]?.getD 0)) = true := by decide
private theorem s6 : shard 6 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf6) j hj)
private def w7 : Array Nat := #[0, 243, 0, 243, 0, 0, 0, 0, 246, 243, 0, 0, 0, 0, 261, 0, 180, 0, 0, 0, 252, 0, 576, 0, 576, 0, 0, 243, 0, 0, 0, 0, 249, 0, 246, 0, 0, 0, 261, 0, 183, 0, 180, 0, 0, 0, 171, 0, 576, 0, 0, 0, 0, 264, 0, 0, 513, 0, 516, 0, 648, 0, 0, 0, 657, 0, 657, 0, 0, 0, 0, 531, 648, 0, 0, 0, 0, 657, 0, 657, 0]
private def z7 : Array Nat := #[0, 162, 0, 567, 0, 0, 0, 0, 246, 243, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 171, 0, 171, 0, 171, 0, 0, 162, 0, 0, 0, 0, 249, 0, 273, 0, 0, 0, 288, 0, 237, 0, 180, 0, 0, 0, 171, 0, 171, 0, 0, 0, 0, 75, 0, 0, 513, 0, 516, 0, 513, 0, 0, 0, 522, 0, 657, 0, 0, 0, 0, 531, 621, 0, 0, 0, 0, 522, 0, 516, 0]
private theorem sf7 : (List.range 81).all (fun j => fast (81*7+j) (w7[j]?.getD 0) (z7[j]?.getD 0)) = true := by decide
private theorem s7 : shard 7 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf7) j hj)
private def w8 : Array Nat := #[243, 0, 0, 0, 0, 249, 0, 246, 0, 0, 0, 261, 0, 102, 0, 504, 0, 0, 0, 495, 0, 495, 0, 0, 0, 0, 264, 0, 0, 405, 0, 408, 0, 567, 0, 0, 0, 576, 0, 576, 0, 0, 0, 0, 423, 567, 0, 0, 0, 0, 576, 0, 684, 0, 0, 405, 0, 567, 0, 0, 0, 0, 408, 405, 0, 0, 0, 0, 423, 0, 423, 0, 0, 0, 414, 0, 576, 0, 576, 0, 0]
private def z8 : Array Nat := #[486, 0, 0, 0, 0, 249, 0, 165, 0, 0, 0, 180, 0, 183, 0, 99, 0, 0, 0, 90, 0, 90, 0, 0, 0, 0, 501, 0, 0, 405, 0, 219, 0, 675, 0, 0, 0, 684, 0, 576, 0, 0, 0, 0, 234, 405, 0, 0, 0, 0, 684, 0, 684, 0, 0, 405, 0, 405, 0, 0, 0, 0, 411, 405, 0, 0, 0, 0, 423, 0, 207, 0, 0, 0, 414, 0, 201, 0, 423, 0, 0]
private theorem sf8 : (List.range 81).all (fun j => fast (81*8+j) (w8[j]?.getD 0) (z8[j]?.getD 0)) = true := by decide
private theorem s8 : shard 8 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf8) j hj)
private def w9 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 750, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 1479, 0, 0, 1458, 0, 783, 0, 1458, 0, 0, 0, 783, 0, 783, 0, 0, 0, 0, 1476, 1458, 0, 0, 0, 0, 1467, 0, 792, 0, 0, 756, 0, 756, 0, 0, 0, 0, 1461, 756, 0, 0, 0, 0, 774, 0, 774, 0, 0, 0, 1467, 0, 765, 0, 1467, 0, 0]
private def z9 : Array Nat := #[0, 0, 0, 0, 0, 1464, 0, 1461, 0, 0, 0, 1476, 0, 15, 0, 747, 0, 0, 0, 738, 0, 738, 0, 0, 0, 0, 15, 0, 0, 1458, 0, 783, 0, 783, 0, 0, 0, 783, 0, 45, 0, 0, 0, 0, 801, 1458, 0, 0, 0, 0, 792, 0, 801, 0, 0, 756, 0, 783, 0, 0, 0, 0, 1515, 783, 0, 0, 0, 0, 774, 0, 774, 0, 0, 0, 1467, 0, 765, 0, 774, 0, 0]
private theorem sf9 : (List.range 81).all (fun j => fast (81*9+j) (w9[j]?.getD 0) (z9[j]?.getD 0)) = true := by decide
private theorem s9 : shard 9 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf9) j hj)
private def w10 : Array Nat := #[0, 0, 1458, 0, 891, 0, 1458, 0, 0, 0, 891, 0, 891, 0, 0, 0, 0, 1476, 1458, 0, 0, 0, 0, 1467, 0, 900, 0, 0, 891, 0, 891, 0, 0, 0, 0, 1461, 891, 0, 0, 0, 0, 909, 0, 909, 0, 0, 0, 1467, 0, 900, 0, 1629, 0, 0, 162, 0, 0, 0, 0, 945, 0, 945, 0, 0, 0, 945, 0, 954, 0, 945, 0, 0, 0, 945, 0, 945, 0, 0, 0, 0, 963]
private def z10 : Array Nat := #[0, 0, 1458, 0, 891, 0, 891, 0, 0, 0, 900, 0, 909, 0, 0, 0, 0, 1461, 0, 0, 0, 0, 0, 900, 0, 900, 0, 0, 783, 0, 891, 0, 0, 0, 0, 1461, 864, 0, 0, 0, 0, 801, 0, 963, 0, 0, 0, 1629, 0, 900, 0, 801, 0, 0, 1620, 0, 0, 0, 0, 945, 0, 945, 0, 0, 0, 45, 0, 954, 0, 945, 0, 0, 0, 945, 0, 171, 0, 0, 0, 0, 1515]
private theorem sf10 : (List.range 81).all (fun j => fast (81*10+j) (w10[j]?.getD 0) (z10[j]?.getD 0)) = true := by decide
private theorem s10 : shard 10 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf10) j hj)
private def w11 : Array Nat := #[0, 810, 0, 810, 0, 0, 0, 0, 1461, 810, 0, 0, 0, 0, 828, 0, 828, 0, 0, 0, 1467, 0, 819, 0, 1629, 0, 0, 81, 0, 0, 0, 0, 945, 0, 945, 0, 0, 0, 945, 0, 954, 0, 945, 0, 0, 0, 945, 0, 90, 0, 0, 0, 0, 1629, 0, 0, 1620, 0, 918, 0, 1620, 0, 0, 0, 918, 0, 864, 0, 0, 0, 0, 1638, 1620, 0, 0, 0, 0, 1629, 0, 1629, 0]
private def z11 : Array Nat := #[0, 891, 0, 810, 0, 0, 0, 0, 1461, 0, 0, 0, 0, 0, 909, 0, 909, 0, 0, 0, 1629, 0, 819, 0, 909, 0, 0, 1539, 0, 0, 0, 0, 1623, 0, 945, 0, 0, 0, 1629, 0, 882, 0, 207, 0, 0, 0, 198, 0, 819, 0, 0, 0, 0, 963, 0, 0, 1620, 0, 864, 0, 1620, 0, 0, 0, 1629, 0, 864, 0, 0, 0, 0, 1638, 864, 0, 0, 0, 0, 1629, 0, 927, 0]
private theorem sf11 : (List.range 81).all (fun j => fast (81*11+j) (w11[j]?.getD 0) (z11[j]?.getD 0)) = true := by decide
private theorem s11 : shard 11 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf11) j hj)
private def w12 : Array Nat := #[0, 0, 1458, 0, 1215, 0, 1458, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 1476, 1458, 0, 0, 0, 0, 1467, 0, 1467, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 1461, 1215, 0, 0, 0, 0, 1233, 0, 1260, 0, 0, 0, 1467, 0, 1224, 0, 1467, 0, 0, 486, 0, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 1269, 0, 1278, 0, 1269, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 1521]
private def z12 : Array Nat := #[0, 0, 1458, 0, 1215, 0, 1458, 0, 0, 0, 1467, 0, 1215, 0, 0, 0, 0, 1476, 1215, 0, 0, 0, 0, 1467, 0, 1461, 0, 0, 783, 0, 1215, 0, 0, 0, 0, 1704, 1269, 0, 0, 0, 0, 801, 0, 801, 0, 0, 0, 1467, 0, 1251, 0, 1494, 0, 0, 1944, 0, 0, 0, 0, 1269, 0, 1488, 0, 0, 0, 1521, 0, 1260, 0, 1269, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 1515]
private theorem sf12 : (List.range 81).all (fun j => fast (81*12+j) (w12[j]?.getD 0) (z12[j]?.getD 0)) = true := by decide
private theorem s12 : shard 12 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf12) j hj)
private def w13 : Array Nat := #[0, 1215, 0, 1215, 0, 0, 0, 0, 1461, 1215, 0, 0, 0, 0, 1233, 0, 1233, 0, 0, 0, 1467, 0, 1224, 0, 1467, 0, 0, 1296, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1269, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 1629, 0, 0, 1944, 0, 1377, 0, 1944, 0, 0, 0, 1242, 0, 1377, 0, 0, 0, 0, 1962, 1944, 0, 0, 0, 0, 1953, 0, 1629, 0]
private def z13 : Array Nat := #[0, 1215, 0, 1215, 0, 0, 0, 0, 1461, 1215, 0, 0, 0, 0, 1233, 0, 1152, 0, 0, 0, 1467, 0, 900, 0, 1629, 0, 0, 405, 0, 0, 0, 0, 1269, 0, 945, 0, 0, 0, 1269, 0, 1386, 0, 1269, 0, 0, 0, 1269, 0, 1377, 0, 0, 0, 0, 1629, 0, 0, 1944, 0, 1242, 0, 1620, 0, 0, 0, 1242, 0, 1350, 0, 0, 0, 0, 1503, 1944, 0, 0, 0, 0, 1629, 0, 1629, 0]
private theorem sf13 : (List.range 81).all (fun j => fast (81*13+j) (w13[j]?.getD 0) (z13[j]?.getD 0)) = true := by decide
private theorem s13 : shard 13 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf13) j hj)
private def w14 : Array Nat := #[486, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1377, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 1629, 0, 0, 1944, 0, 1296, 0, 1539, 0, 0, 0, 1404, 0, 1296, 0, 0, 0, 0, 1557, 1944, 0, 0, 0, 0, 1548, 0, 1548, 0, 0, 1377, 0, 1296, 0, 0, 0, 0, 1947, 1377, 0, 0, 0, 0, 1395, 0, 1395, 0, 0, 0, 1953, 0, 1305, 0, 1548, 0, 0]
private def z14 : Array Nat := #[1215, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 423, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 90, 0, 0, 0, 0, 1629, 0, 0, 1863, 0, 1404, 0, 1539, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 1665, 1539, 0, 0, 0, 0, 1548, 0, 1656, 0, 0, 1242, 0, 1377, 0, 0, 0, 0, 1866, 1242, 0, 0, 0, 0, 1260, 0, 936, 0, 0, 0, 1629, 0, 1386, 0, 1548, 0, 0]
private theorem sf14 : (List.range 81).all (fun j => fast (81*14+j) (w14[j]?.getD 0) (z14[j]?.getD 0)) = true := by decide
private theorem s14 : shard 14 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf14) j hj)
private def w15 : Array Nat := #[0, 972, 0, 972, 0, 0, 0, 0, 1461, 972, 0, 0, 0, 0, 990, 0, 990, 0, 0, 0, 1467, 0, 981, 0, 1467, 0, 0, 243, 0, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 1269, 0, 1278, 0, 1269, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 1953, 0, 0, 1944, 0, 1242, 0, 1944, 0, 0, 0, 1242, 0, 1242, 0, 0, 0, 0, 1962, 1944, 0, 0, 0, 0, 1953, 0, 1953, 0]
private def z15 : Array Nat := #[0, 972, 0, 972, 0, 0, 0, 0, 1461, 972, 0, 0, 0, 0, 990, 0, 1470, 0, 0, 0, 1467, 0, 1224, 0, 990, 0, 0, 972, 0, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 1953, 0, 1278, 0, 1269, 0, 0, 0, 1269, 0, 522, 0, 0, 0, 0, 1470, 0, 0, 1512, 0, 1242, 0, 1944, 0, 0, 0, 1026, 0, 1026, 0, 0, 0, 0, 1515, 1944, 0, 0, 0, 0, 1953, 0, 1251, 0]
private theorem sf15 : (List.range 81).all (fun j => fast (81*15+j) (w15[j]?.getD 0) (z15[j]?.getD 0)) = true := by decide
private theorem s15 : shard 15 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf15) j hj)
private def w16 : Array Nat := #[243, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1953, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 1953, 0, 0, 1701, 0, 1134, 0, 2025, 0, 0, 0, 1134, 0, 1134, 0, 0, 0, 0, 1638, 1701, 0, 0, 0, 0, 2034, 0, 1629, 0, 0, 1134, 0, 1134, 0, 0, 0, 0, 1704, 1134, 0, 0, 0, 0, 1152, 0, 1152, 0, 0, 0, 1710, 0, 1143, 0, 1953, 0, 0]
private def z16 : Array Nat := #[972, 0, 0, 0, 0, 1947, 0, 975, 0, 0, 0, 1953, 0, 1386, 0, 180, 0, 0, 0, 171, 0, 1305, 0, 0, 0, 0, 1947, 0, 0, 1620, 0, 1134, 0, 1620, 0, 0, 0, 1026, 0, 1134, 0, 0, 0, 0, 1638, 2025, 0, 0, 0, 0, 1629, 0, 954, 0, 0, 999, 0, 1134, 0, 0, 0, 0, 1704, 1026, 0, 0, 0, 0, 1017, 0, 1260, 0, 0, 0, 1953, 0, 1143, 0, 1629, 0, 0]
private theorem sf16 : (List.range 81).all (fun j => fast (81*16+j) (w16[j]?.getD 0) (z16[j]?.getD 0)) = true := by decide
private theorem s16 : shard 16 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf16) j hj)
private def w17 : Array Nat := #[0, 0, 1944, 0, 1296, 0, 1944, 0, 0, 0, 1134, 0, 1296, 0, 0, 0, 0, 1962, 1944, 0, 0, 0, 0, 1953, 0, 1305, 0, 0, 1053, 0, 1053, 0, 0, 0, 0, 1704, 1053, 0, 0, 0, 0, 1071, 0, 1152, 0, 0, 0, 1953, 0, 1062, 0, 1548, 0, 0, 2025, 0, 0, 0, 0, 1404, 0, 1404, 0, 0, 0, 1188, 0, 1413, 0, 1404, 0, 0, 0, 1404, 0, 1350, 0, 0, 0, 0, 2115]
private def z17 : Array Nat := #[0, 0, 1944, 0, 1134, 0, 1134, 0, 0, 0, 1134, 0, 1305, 0, 0, 0, 0, 1638, 1944, 0, 0, 0, 0, 1143, 0, 1152, 0, 0, 1134, 0, 1053, 0, 0, 0, 0, 1623, 1134, 0, 0, 0, 0, 1152, 0, 1179, 0, 0, 0, 1548, 0, 1170, 0, 2142, 0, 0, 405, 0, 0, 0, 0, 1188, 0, 1404, 0, 0, 0, 1188, 0, 1359, 0, 1188, 0, 0, 0, 1188, 0, 1350, 0, 0, 0, 0, 2115]
private theorem sf17 : (List.range 81).all (fun j => fast (81*17+j) (w17[j]?.getD 0) (z17[j]?.getD 0)) = true := by decide
private theorem s17 : shard 17 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf17) j hj)
private def w18 : Array Nat := #[0, 0, 729, 0, 732, 0, 729, 0, 0, 0, 738, 0, 738, 0, 0, 0, 0, 747, 729, 0, 0, 0, 0, 738, 0, 738, 0, 0, 54, 0, 54, 0, 0, 0, 0, 732, 54, 0, 0, 0, 0, 72, 0, 72, 0, 0, 0, 738, 0, 63, 0, 738, 0, 0, 1458, 0, 0, 0, 0, 783, 0, 783, 0, 0, 0, 783, 0, 792, 0, 783, 0, 0, 0, 783, 0, 783, 0, 0, 0, 0, 792]
private def z18 : Array Nat := #[0, 0, 729, 0, 732, 0, 729, 0, 0, 0, 738, 0, 18, 0, 0, 0, 0, 747, 0, 0, 0, 0, 0, 738, 0, 732, 0, 0, 54, 0, 54, 0, 0, 0, 0, 60, 54, 0, 0, 0, 0, 72, 0, 786, 0, 0, 0, 738, 0, 804, 0, 72, 0, 0, 1458, 0, 0, 0, 0, 783, 0, 786, 0, 0, 0, 783, 0, 45, 0, 783, 0, 0, 0, 783, 0, 36, 0, 0, 0, 0, 801]
private theorem sf18 : (List.range 81).all (fun j => fast (81*18+j) (w18[j]?.getD 0) (z18[j]?.getD 0)) = true := by decide
private theorem s18 : shard 18 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf18) j hj)
private def w19 : Array Nat := #[0, 162, 0, 162, 0, 0, 0, 0, 732, 162, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 738, 0, 171, 0, 738, 0, 0, 1539, 0, 0, 0, 0, 891, 0, 891, 0, 0, 0, 891, 0, 900, 0, 891, 0, 0, 0, 891, 0, 891, 0, 0, 0, 0, 900, 0, 0, 891, 0, 894, 0, 891, 0, 0, 0, 900, 0, 900, 0, 0, 0, 0, 909, 891, 0, 0, 0, 0, 900, 0, 900, 0]
private def z19 : Array Nat := #[0, 891, 0, 162, 0, 0, 0, 0, 732, 0, 0, 0, 0, 0, 909, 0, 909, 0, 0, 0, 738, 0, 171, 0, 909, 0, 0, 891, 0, 0, 0, 0, 891, 0, 891, 0, 0, 0, 900, 0, 900, 0, 891, 0, 0, 0, 891, 0, 900, 0, 0, 0, 0, 900, 0, 0, 783, 0, 759, 0, 891, 0, 0, 0, 900, 0, 45, 0, 0, 0, 0, 774, 864, 0, 0, 0, 0, 900, 0, 900, 0]
private theorem sf19 : (List.range 81).all (fun j => fast (81*19+j) (w19[j]?.getD 0) (z19[j]?.getD 0)) = true := by decide
private theorem s19 : shard 19 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf19) j hj)
private def w20 : Array Nat := #[1458, 0, 0, 0, 0, 891, 0, 891, 0, 0, 0, 891, 0, 900, 0, 891, 0, 0, 0, 891, 0, 90, 0, 0, 0, 0, 900, 0, 0, 810, 0, 813, 0, 810, 0, 0, 0, 819, 0, 819, 0, 0, 0, 0, 828, 810, 0, 0, 0, 0, 819, 0, 819, 0, 0, 189, 0, 189, 0, 0, 0, 0, 945, 189, 0, 0, 0, 0, 954, 0, 954, 0, 0, 0, 945, 0, 198, 0, 945, 0, 0]
private def z20 : Array Nat := #[0, 0, 0, 0, 0, 894, 0, 891, 0, 0, 0, 909, 0, 894, 0, 909, 0, 0, 0, 900, 0, 90, 0, 0, 0, 0, 900, 0, 0, 891, 0, 894, 0, 810, 0, 0, 0, 819, 0, 819, 0, 0, 0, 0, 909, 810, 0, 0, 0, 0, 819, 0, 927, 0, 0, 189, 0, 135, 0, 0, 0, 0, 945, 864, 0, 0, 0, 0, 207, 0, 207, 0, 0, 0, 900, 0, 198, 0, 900, 0, 0]
private theorem sf20 : (List.range 81).all (fun j => fast (81*20+j) (w20[j]?.getD 0) (z20[j]?.getD 0)) = true := by decide
private theorem s20 : shard 20 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf20) j hj)
private def w21 : Array Nat := #[0, 486, 0, 486, 0, 0, 0, 0, 732, 486, 0, 0, 0, 0, 504, 0, 1233, 0, 0, 0, 738, 0, 495, 0, 738, 0, 0, 1701, 0, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 1215, 0, 1224, 0, 1215, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 1224, 0, 0, 1215, 0, 1218, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 0, 0, 0, 1233, 1215, 0, 0, 0, 0, 1224, 0, 1224, 0]
private def z21 : Array Nat := #[0, 1215, 0, 486, 0, 0, 0, 0, 1221, 1215, 0, 0, 0, 0, 1233, 0, 741, 0, 0, 0, 738, 0, 741, 0, 738, 0, 0, 1215, 0, 0, 0, 0, 1215, 0, 783, 0, 0, 0, 1224, 0, 786, 0, 1215, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 792, 0, 0, 783, 0, 759, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 0, 0, 0, 774, 1215, 0, 0, 0, 0, 1224, 0, 765, 0]
private theorem sf21 : (List.range 81).all (fun j => fast (81*21+j) (w21[j]?.getD 0) (z21[j]?.getD 0)) = true := by decide
private theorem s21 : shard 21 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf21) j hj)
private def w22 : Array Nat := #[1701, 0, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 1215, 0, 1224, 0, 1215, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 1224, 0, 0, 1215, 0, 1218, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 0, 0, 0, 1233, 1215, 0, 0, 0, 0, 1224, 0, 900, 0, 0, 1377, 0, 648, 0, 0, 0, 0, 1269, 1377, 0, 0, 0, 0, 1278, 0, 954, 0, 0, 0, 1269, 0, 657, 0, 1269, 0, 0]
private def z22 : Array Nat := #[1215, 0, 0, 0, 0, 1215, 0, 891, 0, 0, 0, 1215, 0, 423, 0, 1215, 0, 0, 0, 1215, 0, 414, 0, 0, 0, 0, 900, 0, 0, 1215, 0, 1137, 0, 891, 0, 0, 0, 900, 0, 1386, 0, 0, 0, 0, 1152, 1215, 0, 0, 0, 0, 900, 0, 900, 0, 0, 513, 0, 1377, 0, 0, 0, 0, 945, 513, 0, 0, 0, 0, 531, 0, 954, 0, 0, 0, 1269, 0, 1386, 0, 900, 0, 0]
private theorem sf22 : (List.range 81).all (fun j => fast (81*22+j) (w22[j]?.getD 0) (z22[j]?.getD 0)) = true := by decide
private theorem s22 : shard 22 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf22) j hj)
private def w23 : Array Nat := #[0, 0, 1215, 0, 1218, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 0, 0, 0, 1233, 1215, 0, 0, 0, 0, 1224, 0, 819, 0, 0, 1296, 0, 567, 0, 0, 0, 0, 1377, 1296, 0, 0, 0, 0, 1386, 0, 1386, 0, 0, 0, 1377, 0, 1305, 0, 1377, 0, 0, 1944, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1377, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 1386]
private def z23 : Array Nat := #[0, 0, 1215, 0, 894, 0, 810, 0, 0, 0, 819, 0, 342, 0, 0, 0, 0, 909, 1215, 0, 0, 0, 0, 819, 0, 819, 0, 0, 1404, 0, 1296, 0, 0, 0, 0, 1377, 540, 0, 0, 0, 0, 1386, 0, 1422, 0, 0, 0, 1377, 0, 684, 0, 1377, 0, 0, 1863, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1269, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1548, 0, 0, 0, 0, 1386]
private theorem sf23 : (List.range 81).all (fun j => fast (81*23+j) (w23[j]?.getD 0) (z23[j]?.getD 0)) = true := by decide
private theorem s23 : shard 23 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf23) j hj)
private def w24 : Array Nat := #[1458, 0, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 1215, 0, 1224, 0, 1215, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 1224, 0, 0, 972, 0, 975, 0, 972, 0, 0, 0, 981, 0, 981, 0, 0, 0, 0, 990, 972, 0, 0, 0, 0, 981, 0, 1224, 0, 0, 513, 0, 513, 0, 0, 0, 0, 1269, 513, 0, 0, 0, 0, 1278, 0, 1278, 0, 0, 0, 1269, 0, 522, 0, 1269, 0, 0]
private def z24 : Array Nat := #[1458, 0, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 1215, 0, 0, 0, 1215, 0, 1224, 0, 0, 0, 0, 1224, 0, 0, 972, 0, 786, 0, 1215, 0, 0, 0, 1224, 0, 1224, 0, 0, 0, 0, 801, 972, 0, 0, 0, 0, 1224, 0, 1251, 0, 0, 1242, 0, 513, 0, 0, 0, 0, 1269, 297, 0, 0, 0, 0, 1278, 0, 1260, 0, 0, 0, 1269, 0, 522, 0, 1269, 0, 0]
private theorem sf24 : (List.range 81).all (fun j => fast (81*24+j) (w24[j]?.getD 0) (z24[j]?.getD 0)) = true := by decide
private theorem s24 : shard 24 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf24) j hj)
private def w25 : Array Nat := #[0, 0, 972, 0, 975, 0, 972, 0, 0, 0, 981, 0, 1224, 0, 0, 0, 0, 990, 972, 0, 0, 0, 0, 981, 0, 1224, 0, 0, 405, 0, 405, 0, 0, 0, 0, 1377, 405, 0, 0, 0, 0, 1386, 0, 1386, 0, 0, 0, 1377, 0, 414, 0, 1377, 0, 0, 1701, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1242, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 1386]
private def z25 : Array Nat := #[0, 0, 972, 0, 1218, 0, 1215, 0, 0, 0, 1224, 0, 1305, 0, 0, 0, 0, 1233, 1296, 0, 0, 0, 0, 1224, 0, 900, 0, 0, 1134, 0, 405, 0, 0, 0, 0, 1269, 1134, 0, 0, 0, 0, 1386, 0, 1386, 0, 0, 0, 900, 0, 1413, 0, 1377, 0, 0, 1620, 0, 0, 0, 0, 1350, 0, 1242, 0, 0, 0, 1026, 0, 1386, 0, 1350, 0, 0, 0, 1350, 0, 1350, 0, 0, 0, 0, 1251]
private theorem sf25 : (List.range 81).all (fun j => fast (81*25+j) (w25[j]?.getD 0) (z25[j]?.getD 0)) = true := by decide
private theorem s25 : shard 25 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf25) j hj)
private def w26 : Array Nat := #[0, 1296, 0, 567, 0, 0, 0, 0, 1377, 1296, 0, 0, 0, 0, 1386, 0, 1386, 0, 0, 0, 1377, 0, 576, 0, 1377, 0, 0, 1539, 0, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 1134, 0, 1305, 0, 1296, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 1305, 0, 0, 1134, 0, 1137, 0, 1296, 0, 0, 0, 1305, 0, 1305, 0, 0, 0, 0, 1152, 1296, 0, 0, 0, 0, 1305, 0, 1305, 0]
private def z26 : Array Nat := #[0, 405, 0, 1296, 0, 0, 0, 0, 1377, 405, 0, 0, 0, 0, 423, 0, 1386, 0, 0, 0, 1224, 0, 1305, 0, 423, 0, 0, 1539, 0, 0, 0, 0, 1134, 0, 1404, 0, 0, 0, 1134, 0, 1305, 0, 1134, 0, 0, 0, 1134, 0, 1296, 0, 0, 0, 0, 1413, 0, 0, 1134, 0, 1137, 0, 1134, 0, 0, 0, 1143, 0, 1305, 0, 0, 0, 0, 1152, 1269, 0, 0, 0, 0, 1143, 0, 1386, 0]
private theorem sf26 : (List.range 81).all (fun j => fast (81*26+j) (w26[j]?.getD 0) (z26[j]?.getD 0)) = true := by decide
private theorem s26 : shard 26 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf26) j hj)
private def w27 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 21, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 21, 0, 0, 4374, 0, 2241, 0, 4374, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 4392, 4374, 0, 0, 0, 0, 4383, 0, 4383, 0, 0, 2214, 0, 2214, 0, 0, 0, 0, 4431, 2214, 0, 0, 0, 0, 2232, 0, 2232, 0, 0, 0, 4383, 0, 2223, 0, 4383, 0, 0]
private def z27 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 15, 0, 4392, 0, 0, 0, 4383, 0, 4383, 0, 0, 0, 0, 15, 0, 0, 2241, 0, 33, 0, 4374, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 2247, 4374, 0, 0, 0, 0, 4383, 0, 2244, 0, 0, 2214, 0, 2214, 0, 0, 0, 0, 2220, 2214, 0, 0, 0, 0, 2232, 0, 4440, 0, 0, 0, 4437, 0, 2220, 0, 4383, 0, 0]
private theorem sf27 : (List.range 81).all (fun j => fast (81*27+j) (w27[j]?.getD 0) (z27[j]?.getD 0)) = true := by decide
private theorem s27 : shard 27 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf27) j hj)
private def w28 : Array Nat := #[0, 0, 4374, 0, 2349, 0, 4374, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 0, 4392, 4374, 0, 0, 0, 0, 4383, 0, 4383, 0, 0, 2349, 0, 2349, 0, 0, 0, 0, 4377, 2349, 0, 0, 0, 0, 2367, 0, 2394, 0, 0, 0, 4383, 0, 2358, 0, 4383, 0, 0, 162, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 2403, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 4437]
private def z28 : Array Nat := #[0, 0, 4374, 0, 2349, 0, 4374, 0, 0, 0, 4383, 0, 2349, 0, 0, 0, 0, 4392, 2349, 0, 0, 0, 0, 4383, 0, 4377, 0, 0, 2403, 0, 2349, 0, 0, 0, 0, 4431, 2241, 0, 0, 0, 0, 2421, 0, 2244, 0, 0, 0, 4383, 0, 2385, 0, 4545, 0, 0, 162, 0, 0, 0, 0, 2403, 0, 30, 0, 0, 0, 4437, 0, 2394, 0, 2403, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 4431]
private theorem sf28 : (List.range 81).all (fun j => fast (81*28+j) (w28[j]?.getD 0) (z28[j]?.getD 0)) = true := by decide
private theorem s28 : shard 28 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf28) j hj)
private def w29 : Array Nat := #[0, 2268, 0, 2268, 0, 0, 0, 0, 4377, 2268, 0, 0, 0, 0, 2286, 0, 2367, 0, 0, 0, 4383, 0, 2277, 0, 4383, 0, 0, 81, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 2403, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 4545, 0, 0, 4536, 0, 2376, 0, 4536, 0, 0, 0, 2376, 0, 2376, 0, 0, 0, 0, 4554, 4536, 0, 0, 0, 0, 4545, 0, 4545, 0]
private def z29 : Array Nat := #[0, 2349, 0, 2268, 0, 0, 0, 0, 2355, 2349, 0, 0, 0, 0, 2367, 0, 4386, 0, 0, 0, 4383, 0, 4548, 0, 4545, 0, 0, 81, 0, 0, 0, 0, 2403, 0, 192, 0, 0, 0, 2403, 0, 2406, 0, 2403, 0, 0, 0, 2403, 0, 4464, 0, 0, 0, 0, 4545, 0, 0, 2376, 0, 2376, 0, 4536, 0, 0, 0, 2376, 0, 2322, 0, 0, 0, 0, 2394, 4428, 0, 0, 0, 0, 4545, 0, 4545, 0]
private theorem sf29 : (List.range 81).all (fun j => fast (81*29+j) (w29[j]?.getD 0) (z29[j]?.getD 0)) = true := by decide
private theorem s29 : shard 29 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf29) j hj)
private def w30 : Array Nat := #[0, 0, 4374, 0, 2673, 0, 4374, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 4392, 4374, 0, 0, 0, 0, 4383, 0, 4383, 0, 0, 2700, 0, 2673, 0, 0, 0, 0, 4620, 2673, 0, 0, 0, 0, 2718, 0, 2259, 0, 0, 0, 4383, 0, 2709, 0, 4383, 0, 0, 486, 0, 0, 0, 0, 2727, 0, 489, 0, 0, 0, 2727, 0, 2718, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 4437]
private def z30 : Array Nat := #[0, 0, 0, 0, 249, 0, 4374, 0, 0, 0, 4383, 0, 2673, 0, 0, 0, 0, 264, 2673, 0, 0, 0, 0, 4383, 0, 4383, 0, 0, 2241, 0, 2700, 0, 0, 0, 0, 2247, 2241, 0, 0, 0, 0, 2259, 0, 2487, 0, 0, 0, 4626, 0, 4440, 0, 4383, 0, 0, 486, 0, 0, 0, 0, 303, 0, 30, 0, 0, 0, 4437, 0, 4440, 0, 4437, 0, 0, 0, 36, 0, 4869, 0, 0, 0, 0, 4437]
private theorem sf30 : (List.range 81).all (fun j => fast (81*30+j) (w30[j]?.getD 0) (z30[j]?.getD 0)) = true := by decide
private theorem s30 : shard 30 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf30) j hj)
private def w31 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 4377, 2673, 0, 0, 0, 0, 2691, 0, 2367, 0, 0, 0, 4383, 0, 2358, 0, 4383, 0, 0, 567, 0, 0, 0, 0, 2835, 0, 2403, 0, 0, 0, 2727, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 4869, 0, 0, 4860, 0, 2835, 0, 4860, 0, 0, 0, 2700, 0, 2835, 0, 0, 0, 0, 4878, 4860, 0, 0, 0, 0, 4869, 0, 4869, 0]
private def z31 : Array Nat := #[0, 2592, 0, 2349, 0, 0, 0, 0, 4620, 2673, 0, 0, 0, 0, 2610, 0, 4386, 0, 0, 0, 4383, 0, 2358, 0, 4383, 0, 0, 405, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 2727, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 2835, 0, 0, 0, 0, 4437, 0, 0, 2700, 0, 2376, 0, 4860, 0, 0, 0, 2700, 0, 2700, 0, 0, 0, 0, 4419, 4860, 0, 0, 0, 0, 4869, 0, 4410, 0]
private theorem sf31 : (List.range 81).all (fun j => fast (81*31+j) (w31[j]?.getD 0) (z31[j]?.getD 0)) = true := by decide
private theorem s31 : shard 31 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf31) j hj)
private def w32 : Array Nat := #[486, 0, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 2835, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 4545, 0, 0, 4860, 0, 2862, 0, 4860, 0, 0, 0, 2862, 0, 2754, 0, 0, 0, 0, 4797, 4860, 0, 0, 0, 0, 4869, 0, 4464, 0, 0, 2835, 0, 2754, 0, 0, 0, 0, 4782, 2835, 0, 0, 0, 0, 2853, 0, 2313, 0, 0, 0, 4869, 0, 2844, 0, 4869, 0, 0]
private def z32 : Array Nat := #[4860, 0, 0, 0, 0, 2835, 0, 408, 0, 0, 0, 423, 0, 4548, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 4545, 0, 0, 4779, 0, 2862, 0, 4779, 0, 0, 0, 2646, 0, 2862, 0, 0, 0, 0, 4797, 4860, 0, 0, 0, 0, 4788, 0, 4572, 0, 0, 2376, 0, 2835, 0, 0, 0, 0, 4674, 2700, 0, 0, 0, 0, 2394, 0, 2394, 0, 0, 0, 4788, 0, 2304, 0, 4545, 0, 0]
private theorem sf32 : (List.range 81).all (fun j => fast (81*32+j) (w32[j]?.getD 0) (z32[j]?.getD 0)) = true := by decide
private theorem s32 : shard 32 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf32) j hj)
private def w33 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 4377, 2430, 0, 0, 0, 0, 2448, 0, 2433, 0, 0, 0, 4383, 0, 2682, 0, 4383, 0, 0, 243, 0, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 2727, 0, 2736, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 4869, 0, 0, 2700, 0, 2700, 0, 4860, 0, 0, 0, 2700, 0, 2700, 0, 0, 0, 0, 2718, 4860, 0, 0, 0, 0, 4869, 0, 4869, 0]
private def z33 : Array Nat := #[0, 0, 0, 2673, 0, 0, 0, 0, 2436, 2430, 0, 0, 0, 0, 24, 0, 4386, 0, 0, 0, 4383, 0, 4386, 0, 4383, 0, 0, 4617, 0, 0, 0, 0, 2727, 0, 57, 0, 0, 0, 72, 0, 4449, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 75, 0, 0, 4428, 0, 2700, 0, 2700, 0, 0, 0, 2709, 0, 2700, 0, 0, 0, 0, 4446, 2700, 0, 0, 0, 0, 2709, 0, 4431, 0]
private theorem sf33 : (List.range 81).all (fun j => fast (81*33+j) (w33[j]?.getD 0) (z33[j]?.getD 0)) = true := by decide
private theorem s33 : shard 33 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf33) j hj)
private def w34 : Array Nat := #[243, 0, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 4869, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 4869, 0, 0, 4617, 0, 2592, 0, 4617, 0, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 4635, 4617, 0, 0, 0, 0, 4626, 0, 4545, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 4620, 2592, 0, 0, 0, 0, 2610, 0, 2718, 0, 0, 0, 4626, 0, 2601, 0, 4626, 0, 0]
private def z34 : Array Nat := #[4617, 0, 0, 0, 0, 249, 0, 4620, 0, 0, 0, 4869, 0, 2844, 0, 4869, 0, 0, 0, 171, 0, 2835, 0, 0, 0, 0, 4869, 0, 0, 4617, 0, 2403, 0, 4536, 0, 0, 0, 2403, 0, 2592, 0, 0, 0, 0, 4446, 4617, 0, 0, 0, 0, 4545, 0, 4545, 0, 0, 2700, 0, 2592, 0, 0, 0, 0, 4431, 2457, 0, 0, 0, 0, 2718, 0, 2394, 0, 0, 0, 4626, 0, 2385, 0, 4869, 0, 0]
private theorem sf34 : (List.range 81).all (fun j => fast (81*34+j) (w34[j]?.getD 0) (z34[j]?.getD 0)) = true := by decide
private theorem s34 : shard 34 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf34) j hj)
private def w35 : Array Nat := #[0, 0, 4860, 0, 2754, 0, 4860, 0, 0, 0, 2592, 0, 2754, 0, 0, 0, 0, 4878, 4860, 0, 0, 0, 0, 4869, 0, 4869, 0, 0, 2592, 0, 2511, 0, 0, 0, 0, 4620, 2511, 0, 0, 0, 0, 2610, 0, 2637, 0, 0, 0, 4626, 0, 2790, 0, 4869, 0, 0, 567, 0, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 2862, 0, 2871, 0, 2862, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 0, 5031]
private def z35 : Array Nat := #[0, 0, 2592, 0, 4539, 0, 4860, 0, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 4554, 4860, 0, 0, 0, 0, 4869, 0, 4545, 0, 0, 2619, 0, 2619, 0, 0, 0, 0, 4431, 2592, 0, 0, 0, 0, 2637, 0, 2406, 0, 0, 0, 4545, 0, 2871, 0, 4464, 0, 0, 405, 0, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 2646, 0, 2871, 0, 2862, 0, 0, 0, 2862, 0, 2808, 0, 0, 0, 0, 4599]
private theorem sf35 : (List.range 81).all (fun j => fast (81*35+j) (w35[j]?.getD 0) (z35[j]?.getD 0)) = true := by decide
private theorem s35 : shard 35 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf35) j hj)
private def w36 : Array Nat := #[0, 0, 5103, 0, 5106, 0, 5103, 0, 0, 0, 5112, 0, 5112, 0, 0, 0, 0, 5121, 5103, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 1461, 2241, 0, 0, 0, 0, 2259, 0, 801, 0, 0, 0, 4383, 0, 792, 0, 4383, 0, 0, 4374, 0, 0, 0, 0, 5157, 0, 5157, 0, 0, 0, 5157, 0, 5166, 0, 5157, 0, 0, 0, 5157, 0, 5157, 0, 0, 0, 0, 5166]
private def z36 : Array Nat := #[0, 0, 3645, 0, 735, 0, 5103, 0, 0, 0, 5112, 0, 747, 0, 0, 0, 0, 1479, 3645, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 783, 0, 2970, 0, 0, 0, 0, 1461, 2241, 0, 0, 0, 0, 801, 0, 5175, 0, 0, 0, 5841, 0, 5166, 0, 5112, 0, 0, 1458, 0, 0, 0, 0, 5157, 0, 5157, 0, 0, 0, 3699, 0, 5166, 0, 5157, 0, 0, 0, 5157, 0, 4383, 0, 0, 0, 0, 5166]
private theorem sf36 : (List.range 81).all (fun j => fast (81*36+j) (w36[j]?.getD 0) (z36[j]?.getD 0)) = true := by decide
private theorem s36 : shard 36 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf36) j hj)
private def w37 : Array Nat := #[0, 2349, 0, 2349, 0, 0, 0, 0, 4377, 2349, 0, 0, 0, 0, 2367, 0, 909, 0, 0, 0, 4383, 0, 2358, 0, 4383, 0, 0, 4455, 0, 0, 0, 0, 5265, 0, 5265, 0, 0, 0, 3807, 0, 3132, 0, 5265, 0, 0, 0, 5265, 0, 5265, 0, 0, 0, 0, 5841, 0, 0, 3807, 0, 3105, 0, 5265, 0, 0, 0, 3105, 0, 3105, 0, 0, 0, 0, 3825, 3807, 0, 0, 0, 0, 5274, 0, 5274, 0]
private def z37 : Array Nat := #[0, 891, 0, 2349, 0, 0, 0, 0, 1461, 3807, 0, 0, 0, 0, 909, 0, 909, 0, 0, 0, 4383, 0, 900, 0, 5112, 0, 0, 3807, 0, 0, 0, 0, 3807, 0, 5157, 0, 0, 0, 3699, 0, 3132, 0, 3807, 0, 0, 0, 3807, 0, 3807, 0, 0, 0, 0, 5166, 0, 0, 3672, 0, 3105, 0, 3807, 0, 0, 0, 3816, 0, 3132, 0, 0, 0, 0, 5148, 3807, 0, 0, 0, 0, 3816, 0, 5139, 0]
private theorem sf37 : (List.range 81).all (fun j => fast (81*37+j) (w37[j]?.getD 0) (z37[j]?.getD 0)) = true := by decide
private theorem s37 : shard 37 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf37) j hj)
private def w38 : Array Nat := #[4374, 0, 0, 0, 0, 5265, 0, 5265, 0, 0, 0, 3807, 0, 5274, 0, 5265, 0, 0, 0, 5265, 0, 3807, 0, 0, 0, 0, 5274, 0, 0, 3726, 0, 3051, 0, 5184, 0, 0, 0, 3051, 0, 3051, 0, 0, 0, 0, 5283, 5184, 0, 0, 0, 0, 5193, 0, 5193, 0, 0, 2376, 0, 2376, 0, 0, 0, 0, 5319, 2376, 0, 0, 0, 0, 5328, 0, 5328, 0, 0, 0, 5319, 0, 2385, 0, 5319, 0, 0]
private def z38 : Array Nat := #[4374, 0, 0, 0, 0, 3807, 0, 5265, 0, 0, 0, 3807, 0, 828, 0, 3807, 0, 0, 0, 3807, 0, 819, 0, 0, 0, 0, 5274, 0, 0, 3807, 0, 3051, 0, 5265, 0, 0, 0, 3132, 0, 3051, 0, 0, 0, 0, 3852, 3726, 0, 0, 0, 0, 5274, 0, 5274, 0, 0, 2376, 0, 2376, 0, 0, 0, 0, 5319, 2376, 0, 0, 0, 0, 2394, 0, 5328, 0, 0, 0, 3861, 0, 3114, 0, 4545, 0, 0]
private theorem sf38 : (List.range 81).all (fun j => fast (81*38+j) (w38[j]?.getD 0) (z38[j]?.getD 0)) = true := by decide
private theorem s38 : shard 38 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf38) j hj)
private def w39 : Array Nat := #[0, 1215, 0, 2673, 0, 0, 0, 0, 1461, 2673, 0, 0, 0, 0, 1233, 0, 1233, 0, 0, 0, 4383, 0, 1224, 0, 4383, 0, 0, 4617, 0, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 4131, 0, 3456, 0, 5589, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 0, 5841, 0, 0, 4131, 0, 3429, 0, 5589, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 0, 5148, 5589, 0, 0, 0, 0, 5598, 0, 5598, 0]
private def z39 : Array Nat := #[0, 1215, 0, 1215, 0, 0, 0, 0, 1461, 1215, 0, 0, 0, 0, 1233, 0, 1470, 0, 0, 0, 1467, 0, 5598, 0, 4383, 0, 0, 4617, 0, 0, 0, 0, 3699, 0, 5157, 0, 0, 0, 3699, 0, 3456, 0, 3699, 0, 0, 0, 3699, 0, 5589, 0, 0, 0, 0, 5841, 0, 0, 3672, 0, 3429, 0, 3672, 0, 0, 0, 3681, 0, 3429, 0, 0, 0, 0, 3690, 4131, 0, 0, 0, 0, 3681, 0, 5139, 0]
private theorem sf39 : (List.range 81).all (fun j => fast (81*39+j) (w39[j]?.getD 0) (z39[j]?.getD 0)) = true := by decide
private theorem s39 : shard 39 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf39) j hj)
private def w40 : Array Nat := #[4617, 0, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 0, 5841, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 0, 3456, 0, 3564, 0, 0, 0, 0, 5607, 5589, 0, 0, 0, 0, 5598, 0, 5598, 0, 0, 1377, 0, 2835, 0, 0, 0, 0, 5643, 1377, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 0, 5643, 0, 3618, 0, 5643, 0, 0]
private def z40 : Array Nat := #[4617, 0, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 4131, 0, 5598, 0, 5589, 0, 0, 0, 5589, 0, 3564, 0, 0, 0, 0, 5841, 0, 0, 4050, 0, 3132, 0, 5589, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 0, 5175, 5589, 0, 0, 0, 0, 5598, 0, 5517, 0, 0, 1242, 0, 1377, 0, 0, 0, 0, 5643, 2700, 0, 0, 0, 0, 5652, 0, 5328, 0, 0, 0, 5643, 0, 3618, 0, 5643, 0, 0]
private theorem sf40 : (List.range 81).all (fun j => fast (81*40+j) (w40[j]?.getD 0) (z40[j]?.getD 0)) = true := by decide
private theorem s40 : shard 40 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf40) j hj)
private def w41 : Array Nat := #[0, 0, 5589, 0, 3483, 0, 5589, 0, 0, 0, 3564, 0, 3483, 0, 0, 0, 0, 5607, 5589, 0, 0, 0, 0, 5598, 0, 5598, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 5751, 1296, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 0, 5751, 0, 3618, 0, 5751, 0, 0, 4860, 0, 0, 0, 0, 5751, 0, 5751, 0, 0, 0, 4293, 0, 3591, 0, 5751, 0, 0, 0, 5751, 0, 5751, 0, 0, 0, 0, 6003]
private def z41 : Array Nat := #[0, 0, 3807, 0, 3564, 0, 5589, 0, 0, 0, 5598, 0, 3564, 0, 0, 0, 0, 3825, 5589, 0, 0, 0, 0, 5598, 0, 5274, 0, 0, 1404, 0, 1296, 0, 0, 0, 0, 3861, 4320, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 0, 4293, 0, 3618, 0, 5751, 0, 0, 1539, 0, 0, 0, 0, 4293, 0, 3834, 0, 0, 0, 4104, 0, 3591, 0, 4293, 0, 0, 0, 4293, 0, 4293, 0, 0, 0, 0, 6003]
private theorem sf41 : (List.range 81).all (fun j => fast (81*41+j) (w41[j]?.getD 0) (z41[j]?.getD 0)) = true := by decide
private theorem s41 : shard 41 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf41) j hj)
private def w42 : Array Nat := #[4374, 0, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 4131, 0, 5598, 0, 5589, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 0, 5598, 0, 0, 5346, 0, 3213, 0, 5346, 0, 0, 0, 3213, 0, 3213, 0, 0, 0, 0, 5364, 5346, 0, 0, 0, 0, 5355, 0, 5355, 0, 0, 2700, 0, 2700, 0, 0, 0, 0, 5643, 2700, 0, 0, 0, 0, 5652, 0, 5652, 0, 0, 0, 5643, 0, 2709, 0, 5643, 0, 0]
private def z42 : Array Nat := #[4374, 0, 0, 0, 0, 4131, 0, 1461, 0, 0, 0, 4140, 0, 5598, 0, 4131, 0, 0, 0, 4131, 0, 4131, 0, 0, 0, 0, 1470, 0, 0, 3699, 0, 3456, 0, 5346, 0, 0, 0, 3213, 0, 3213, 0, 0, 0, 0, 5175, 5346, 0, 0, 0, 0, 5355, 0, 5166, 0, 0, 1242, 0, 2700, 0, 0, 0, 0, 1515, 4158, 0, 0, 0, 0, 5652, 0, 5652, 0, 0, 0, 4185, 0, 1251, 0, 5643, 0, 0]
private theorem sf42 : (List.range 81).all (fun j => fast (81*42+j) (w42[j]?.getD 0) (z42[j]?.getD 0)) = true := by decide
private theorem s42 : shard 42 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf42) j hj)
private def w43 : Array Nat := #[0, 0, 5346, 0, 3321, 0, 5346, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 0, 5364, 5346, 0, 0, 0, 0, 5355, 0, 5355, 0, 0, 1134, 0, 2592, 0, 0, 0, 0, 4293, 2592, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 0, 4293, 0, 3618, 0, 5751, 0, 0, 4617, 0, 0, 0, 0, 4293, 0, 4293, 0, 0, 0, 4158, 0, 3591, 0, 4293, 0, 0, 0, 4293, 0, 4293, 0, 0, 0, 0, 6327]
private def z43 : Array Nat := #[0, 0, 5346, 0, 3321, 0, 5346, 0, 0, 0, 5355, 0, 3321, 0, 0, 0, 0, 5364, 4131, 0, 0, 0, 0, 5355, 0, 5598, 0, 0, 1134, 0, 1134, 0, 0, 0, 0, 5643, 1134, 0, 0, 0, 0, 4302, 0, 5652, 0, 0, 0, 4185, 0, 3618, 0, 4293, 0, 0, 4617, 0, 0, 0, 0, 4158, 0, 5616, 0, 0, 0, 4158, 0, 3375, 0, 4158, 0, 0, 0, 4158, 0, 4293, 0, 0, 0, 0, 6327]
private theorem sf43 : (List.range 81).all (fun j => fast (81*43+j) (w43[j]?.getD 0) (z43[j]?.getD 0)) = true := by decide
private theorem s43 : shard 43 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf43) j hj)
private def w44 : Array Nat := #[0, 1296, 0, 2754, 0, 0, 0, 0, 5751, 1296, 0, 0, 0, 0, 5760, 0, 5760, 0, 0, 0, 4293, 0, 1305, 0, 5751, 0, 0, 4617, 0, 0, 0, 0, 4212, 0, 5508, 0, 0, 0, 5508, 0, 3537, 0, 4212, 0, 0, 0, 4212, 0, 5670, 0, 0, 0, 0, 6327, 0, 0, 5508, 0, 3510, 0, 4212, 0, 0, 0, 3348, 0, 3510, 0, 0, 0, 0, 5526, 4212, 0, 0, 0, 0, 4221, 0, 5517, 0]
private def z44 : Array Nat := #[0, 1134, 0, 1296, 0, 0, 0, 0, 4293, 2592, 0, 0, 0, 0, 4302, 0, 5760, 0, 0, 0, 4293, 0, 1305, 0, 4293, 0, 0, 1539, 0, 0, 0, 0, 5508, 0, 5508, 0, 0, 0, 4050, 0, 3375, 0, 5508, 0, 0, 0, 5508, 0, 4212, 0, 0, 0, 0, 6003, 0, 0, 4050, 0, 3348, 0, 5508, 0, 0, 0, 3348, 0, 3294, 0, 0, 0, 0, 3852, 4050, 0, 0, 0, 0, 5517, 0, 5517, 0]
private theorem sf44 : (List.range 81).all (fun j => fast (81*44+j) (w44[j]?.getD 0) (z44[j]?.getD 0)) = true := by decide
private theorem s44 : shard 44 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf44) j hj)
private def w45 : Array Nat := #[0, 4374, 0, 4374, 0, 0, 0, 0, 732, 4374, 0, 0, 0, 0, 4392, 0, 4392, 0, 0, 0, 4383, 0, 4383, 0, 4383, 0, 0, 4374, 0, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 2970, 0, 2979, 0, 2970, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 0, 5112, 0, 0, 4428, 0, 4431, 0, 4428, 0, 0, 0, 4437, 0, 4437, 0, 0, 0, 0, 4446, 4428, 0, 0, 0, 0, 4437, 0, 4437, 0]
private def z45 : Array Nat := #[0, 729, 0, 4374, 0, 0, 0, 0, 732, 3645, 0, 0, 0, 0, 747, 0, 732, 0, 0, 0, 738, 0, 4383, 0, 4383, 0, 0, 729, 0, 0, 0, 0, 2970, 0, 732, 0, 0, 0, 2970, 0, 2973, 0, 2970, 0, 0, 0, 2970, 0, 4383, 0, 0, 0, 0, 5112, 0, 0, 783, 0, 5160, 0, 4428, 0, 0, 0, 4437, 0, 4437, 0, 0, 0, 0, 5175, 4428, 0, 0, 0, 0, 4437, 0, 786, 0]
private theorem sf45 : (List.range 81).all (fun j => fast (81*45+j) (w45[j]?.getD 0) (z45[j]?.getD 0)) = true := by decide
private theorem s45 : shard 45 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf45) j hj)
private def w46 : Array Nat := #[4374, 0, 0, 0, 0, 3078, 0, 3078, 0, 0, 0, 3078, 0, 3087, 0, 3078, 0, 0, 0, 3078, 0, 3078, 0, 0, 0, 0, 5112, 0, 0, 891, 0, 2403, 0, 4536, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 909, 4536, 0, 0, 0, 0, 4545, 0, 4545, 0, 0, 891, 0, 4536, 0, 0, 0, 0, 5157, 891, 0, 0, 0, 0, 3132, 0, 3132, 0, 0, 0, 5157, 0, 3132, 0, 5157, 0, 0]
private def z46 : Array Nat := #[4374, 0, 0, 0, 0, 3078, 0, 3078, 0, 0, 0, 747, 0, 3087, 0, 3078, 0, 0, 0, 3078, 0, 4383, 0, 0, 0, 0, 5112, 0, 0, 891, 0, 2403, 0, 891, 0, 0, 0, 3132, 0, 2403, 0, 0, 0, 0, 909, 3078, 0, 0, 0, 0, 900, 0, 5274, 0, 0, 891, 0, 3807, 0, 0, 0, 0, 5157, 3672, 0, 0, 0, 0, 3132, 0, 3132, 0, 0, 0, 3132, 0, 3132, 0, 3132, 0, 0]
private theorem sf46 : (List.range 81).all (fun j => fast (81*46+j) (w46[j]?.getD 0) (z46[j]?.getD 0)) = true := by decide
private theorem s46 : shard 46 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf46) j hj)
private def w47 : Array Nat := #[0, 0, 4536, 0, 4539, 0, 4536, 0, 0, 0, 4545, 0, 4545, 0, 0, 0, 0, 4554, 4536, 0, 0, 0, 0, 4545, 0, 4545, 0, 0, 810, 0, 4455, 0, 0, 0, 0, 5265, 810, 0, 0, 0, 0, 3132, 0, 3132, 0, 0, 0, 5265, 0, 3132, 0, 5265, 0, 0, 810, 0, 0, 0, 0, 3105, 0, 3105, 0, 0, 0, 3105, 0, 3114, 0, 3105, 0, 0, 0, 3105, 0, 3051, 0, 0, 0, 0, 5274]
private def z47 : Array Nat := #[0, 0, 3078, 0, 894, 0, 4536, 0, 0, 0, 4545, 0, 99, 0, 0, 0, 0, 909, 3807, 0, 0, 0, 0, 4545, 0, 4545, 0, 0, 810, 0, 810, 0, 0, 0, 0, 5265, 810, 0, 0, 0, 0, 828, 0, 3132, 0, 0, 0, 819, 0, 4572, 0, 5274, 0, 0, 810, 0, 0, 0, 0, 3051, 0, 3105, 0, 0, 0, 3132, 0, 2394, 0, 3051, 0, 0, 0, 3051, 0, 3051, 0, 0, 0, 0, 5274]
private theorem sf47 : (List.range 81).all (fun j => fast (81*47+j) (w47[j]?.getD 0) (z47[j]?.getD 0)) = true := by decide
private theorem s47 : shard 47 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf47) j hj)
private def w48 : Array Nat := #[4374, 0, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 3402, 0, 3411, 0, 3402, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 0, 5112, 0, 0, 1215, 0, 2727, 0, 4860, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 1233, 4860, 0, 0, 0, 0, 4869, 0, 5598, 0, 0, 1215, 0, 4860, 0, 0, 0, 0, 5157, 1215, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 5157, 0, 3456, 0, 5157, 0, 0]
private def z48 : Array Nat := #[3645, 0, 0, 0, 0, 3402, 0, 732, 0, 0, 0, 747, 0, 5115, 0, 3402, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 0, 5112, 0, 0, 1215, 0, 786, 0, 5589, 0, 0, 0, 3456, 0, 2727, 0, 0, 0, 0, 801, 1215, 0, 0, 0, 0, 5598, 0, 4437, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 5157, 1215, 0, 0, 0, 0, 3456, 0, 5166, 0, 0, 0, 3456, 0, 4410, 0, 5841, 0, 0]
private theorem sf48 : (List.range 81).all (fun j => fast (81*48+j) (w48[j]?.getD 0) (z48[j]?.getD 0)) = true := by decide
private theorem s48 : shard 48 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf48) j hj)
private def w49 : Array Nat := #[0, 0, 4860, 0, 2835, 0, 4860, 0, 0, 0, 3564, 0, 2835, 0, 0, 0, 0, 4878, 4860, 0, 0, 0, 0, 4869, 0, 4869, 0, 0, 1296, 0, 4941, 0, 0, 0, 0, 5589, 1296, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 4860, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 3429, 0, 3573, 0, 3564, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 0, 5598]
private def z49 : Array Nat := #[0, 0, 1215, 0, 3564, 0, 4860, 0, 0, 0, 4869, 0, 3564, 0, 0, 0, 0, 5607, 4860, 0, 0, 0, 0, 4869, 0, 900, 0, 0, 1134, 0, 4779, 0, 0, 0, 0, 5589, 1296, 0, 0, 0, 0, 3456, 0, 3132, 0, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 1215, 0, 0, 0, 0, 3429, 0, 3105, 0, 0, 0, 3429, 0, 3573, 0, 3429, 0, 0, 0, 3429, 0, 3564, 0, 0, 0, 0, 5598]
private theorem sf49 : (List.range 81).all (fun j => fast (81*49+j) (w49[j]?.getD 0) (z49[j]?.getD 0)) = true := by decide
private theorem s49 : shard 49 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf49) j hj)
private def w50 : Array Nat := #[0, 4860, 0, 4860, 0, 0, 0, 0, 5265, 4860, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 3564, 0, 3564, 0, 3564, 0, 0, 4860, 0, 0, 0, 0, 3483, 0, 3564, 0, 0, 0, 3564, 0, 3492, 0, 3483, 0, 0, 0, 3483, 0, 3483, 0, 0, 0, 0, 5598, 0, 0, 1377, 0, 2862, 0, 5022, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 0, 3618, 5022, 0, 0, 0, 0, 3618, 0, 3618, 0]
private def z50 : Array Nat := #[0, 810, 0, 4860, 0, 0, 0, 0, 3564, 1215, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 3564, 0, 3564, 0, 3564, 0, 0, 810, 0, 0, 0, 0, 3564, 0, 3591, 0, 0, 0, 3456, 0, 3600, 0, 3564, 0, 0, 0, 3564, 0, 3483, 0, 0, 0, 0, 5274, 0, 0, 1377, 0, 2862, 0, 1377, 0, 0, 0, 3591, 0, 2862, 0, 0, 0, 0, 3618, 3564, 0, 0, 0, 0, 3618, 0, 5760, 0]
private theorem sf50 : (List.range 81).all (fun j => fast (81*50+j) (w50[j]?.getD 0) (z50[j]?.getD 0)) = true := by decide
private theorem s50 : shard 50 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf50) j hj)
private def w51 : Array Nat := #[0, 0, 1215, 0, 1218, 0, 4860, 0, 0, 0, 4869, 0, 4869, 0, 0, 0, 0, 1233, 4860, 0, 0, 0, 0, 4869, 0, 4869, 0, 0, 4617, 0, 4617, 0, 0, 0, 0, 5589, 4617, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 5589, 0, 3456, 0, 5589, 0, 0, 4617, 0, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 3429, 0, 3438, 0, 3429, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 0, 5598]
private def z51 : Array Nat := #[0, 0, 1215, 0, 1218, 0, 1215, 0, 0, 0, 1224, 0, 4869, 0, 0, 0, 0, 1233, 3402, 0, 0, 0, 0, 1224, 0, 5598, 0, 0, 1242, 0, 4617, 0, 0, 0, 0, 3456, 972, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 3456, 0, 3456, 0, 5589, 0, 0, 972, 0, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 3213, 0, 3438, 0, 3429, 0, 0, 0, 3429, 0, 3456, 0, 0, 0, 0, 5166]
private theorem sf51 : (List.range 81).all (fun j => fast (81*51+j) (w51[j]?.getD 0) (z51[j]?.getD 0)) = true := by decide
private theorem s51 : shard 51 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf51) j hj)
private def w52 : Array Nat := #[0, 4617, 0, 4617, 0, 0, 0, 0, 5589, 4617, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 4617, 0, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 3321, 0, 3330, 0, 3321, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 0, 5355, 0, 0, 1377, 0, 2862, 0, 1377, 0, 0, 0, 3591, 0, 2862, 0, 0, 0, 0, 3618, 1377, 0, 0, 0, 0, 3618, 0, 3618, 0]
private def z52 : Array Nat := #[0, 4617, 0, 4617, 0, 0, 0, 0, 5589, 4617, 0, 0, 0, 0, 3573, 0, 5598, 0, 0, 0, 5841, 0, 3564, 0, 3564, 0, 0, 4617, 0, 0, 0, 0, 3321, 0, 3132, 0, 0, 0, 3213, 0, 3573, 0, 3321, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 0, 5598, 0, 0, 3429, 0, 3591, 0, 1377, 0, 0, 0, 3375, 0, 2646, 0, 0, 0, 0, 5652, 4158, 0, 0, 0, 0, 3618, 0, 3618, 0]
private theorem sf52 : (List.range 81).all (fun j => fast (81*52+j) (w52[j]?.getD 0) (z52[j]?.getD 0)) = true := by decide
private theorem s52 : shard 52 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf52) j hj)
private def w53 : Array Nat := #[4617, 0, 0, 0, 0, 3483, 0, 3483, 0, 0, 0, 3321, 0, 3492, 0, 3483, 0, 0, 0, 3483, 0, 3483, 0, 0, 0, 0, 5598, 0, 0, 1296, 0, 2808, 0, 1296, 0, 0, 0, 3537, 0, 2808, 0, 0, 0, 0, 3618, 1296, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 5751, 1296, 0, 0, 0, 0, 3591, 0, 3591, 0, 0, 0, 3591, 0, 3591, 0, 5751, 0, 0]
private def z53 : Array Nat := #[4617, 0, 0, 0, 0, 3321, 0, 3564, 0, 0, 0, 3321, 0, 3492, 0, 3321, 0, 0, 0, 3321, 0, 3483, 0, 0, 0, 0, 5598, 0, 0, 1134, 0, 3537, 0, 1296, 0, 0, 0, 2646, 0, 3537, 0, 0, 0, 0, 3618, 1296, 0, 0, 0, 0, 1305, 0, 3618, 0, 0, 1134, 0, 1296, 0, 0, 0, 0, 3591, 4050, 0, 0, 0, 0, 3375, 0, 3591, 0, 0, 0, 5643, 0, 3537, 0, 5643, 0, 0]
private theorem sf53 : (List.range 81).all (fun j => fast (81*53+j) (w53[j]?.getD 0) (z53[j]?.getD 0)) = true := by decide
private theorem s53 : shard 53 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf53) j hj)
private def w54 : Array Nat := #[0, 0, 2187, 0, 2190, 0, 2187, 0, 0, 0, 2196, 0, 2196, 0, 0, 0, 0, 2205, 2187, 0, 0, 0, 0, 2196, 0, 2196, 0, 0, 54, 0, 54, 0, 0, 0, 0, 4377, 54, 0, 0, 0, 0, 72, 0, 2259, 0, 0, 0, 2196, 0, 2250, 0, 2196, 0, 0, 4374, 0, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 2241, 0, 2250, 0, 2241, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 2250]
private def z54 : Array Nat := #[0, 0, 0, 0, 6, 0, 2187, 0, 0, 0, 2196, 0, 2196, 0, 0, 0, 0, 2202, 2187, 0, 0, 0, 0, 2196, 0, 4386, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 60, 54, 0, 0, 0, 0, 2259, 0, 57, 0, 0, 0, 4383, 0, 60, 0, 2259, 0, 0, 4374, 0, 0, 0, 0, 2241, 0, 30, 0, 0, 0, 2250, 0, 33, 0, 2241, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 2247]
private theorem sf54 : (List.range 81).all (fun j => fast (81*54+j) (w54[j]?.getD 0) (z54[j]?.getD 0)) = true := by decide
private theorem s54 : shard 54 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf54) j hj)
private def w55 : Array Nat := #[0, 162, 0, 162, 0, 0, 0, 0, 2190, 162, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 2196, 0, 171, 0, 2196, 0, 0, 4455, 0, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 2241, 0, 2358, 0, 2349, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 0, 2358, 0, 0, 2214, 0, 2217, 0, 2349, 0, 0, 0, 2358, 0, 2358, 0, 0, 0, 0, 2232, 2349, 0, 0, 0, 0, 2358, 0, 2358, 0]
private def z55 : Array Nat := #[0, 162, 0, 162, 0, 0, 0, 0, 4377, 162, 0, 0, 0, 0, 180, 0, 2199, 0, 0, 0, 2196, 0, 2358, 0, 180, 0, 0, 4455, 0, 0, 0, 0, 2241, 0, 4404, 0, 0, 0, 2241, 0, 2358, 0, 2241, 0, 0, 0, 2241, 0, 2349, 0, 0, 0, 0, 2259, 0, 0, 2214, 0, 2217, 0, 2214, 0, 0, 0, 2223, 0, 2358, 0, 0, 0, 0, 2232, 2241, 0, 0, 0, 0, 2223, 0, 2217, 0]
private theorem sf55 : (List.range 81).all (fun j => fast (81*55+j) (w55[j]?.getD 0) (z55[j]?.getD 0)) = true := by decide
private theorem s55 : shard 55 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf55) j hj)
private def w56 : Array Nat := #[4374, 0, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 2349, 0, 2358, 0, 2349, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 0, 2358, 0, 0, 2349, 0, 2352, 0, 2268, 0, 0, 0, 2277, 0, 2277, 0, 0, 0, 0, 2367, 2268, 0, 0, 0, 0, 2277, 0, 2358, 0, 0, 189, 0, 189, 0, 0, 0, 0, 2403, 189, 0, 0, 0, 0, 2412, 0, 2412, 0, 0, 0, 2403, 0, 198, 0, 2403, 0, 0]
private def z56 : Array Nat := #[4374, 0, 0, 0, 0, 2349, 0, 2349, 0, 0, 0, 2358, 0, 2358, 0, 2349, 0, 0, 0, 2349, 0, 2358, 0, 0, 0, 0, 2358, 0, 0, 2241, 0, 2406, 0, 2349, 0, 0, 0, 2358, 0, 2277, 0, 0, 0, 0, 2421, 2349, 0, 0, 0, 0, 2358, 0, 2385, 0, 0, 189, 0, 2322, 0, 0, 0, 0, 2403, 135, 0, 0, 0, 0, 2412, 0, 2394, 0, 0, 0, 2403, 0, 2385, 0, 2403, 0, 0]
private theorem sf56 : (List.range 81).all (fun j => fast (81*56+j) (w56[j]?.getD 0) (z56[j]?.getD 0)) = true := by decide
private theorem s56 : shard 56 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf56) j hj)
private def w57 : Array Nat := #[0, 486, 0, 486, 0, 0, 0, 0, 4377, 486, 0, 0, 0, 0, 504, 0, 489, 0, 0, 0, 2196, 0, 2682, 0, 2196, 0, 0, 4617, 0, 0, 0, 0, 2673, 0, 2241, 0, 0, 0, 2241, 0, 2682, 0, 2673, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 2250, 0, 0, 2214, 0, 2217, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 0, 0, 0, 2232, 2673, 0, 0, 0, 0, 2682, 0, 2223, 0]
private def z57 : Array Nat := #[0, 0, 0, 2673, 0, 0, 0, 0, 492, 486, 0, 0, 0, 0, 267, 0, 4386, 0, 0, 0, 4383, 0, 4386, 0, 2196, 0, 0, 4617, 0, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 2250, 0, 2250, 0, 2241, 0, 0, 0, 2241, 0, 2673, 0, 0, 0, 0, 2250, 0, 0, 2484, 0, 33, 0, 2214, 0, 0, 0, 2223, 0, 2682, 0, 0, 0, 0, 4692, 2241, 0, 0, 0, 0, 2223, 0, 2223, 0]
private theorem sf57 : (List.range 81).all (fun j => fast (81*57+j) (w57[j]?.getD 0) (z57[j]?.getD 0)) = true := by decide
private theorem s57 : shard 57 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf57) j hj)
private def w58 : Array Nat := #[4617, 0, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 2673, 0, 2682, 0, 2673, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 2682, 0, 0, 2673, 0, 2595, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 0, 0, 0, 2610, 2673, 0, 0, 0, 0, 2682, 0, 2358, 0, 0, 648, 0, 648, 0, 0, 0, 0, 2727, 648, 0, 0, 0, 0, 2736, 0, 2412, 0, 0, 0, 2727, 0, 657, 0, 2727, 0, 0]
private def z58 : Array Nat := #[2673, 0, 0, 0, 0, 2673, 0, 4620, 0, 0, 0, 2682, 0, 2358, 0, 2673, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 4629, 0, 0, 2241, 0, 2244, 0, 2592, 0, 0, 0, 2601, 0, 2358, 0, 0, 0, 0, 2259, 2673, 0, 0, 0, 0, 2601, 0, 2412, 0, 0, 2700, 0, 648, 0, 0, 0, 0, 2487, 513, 0, 0, 0, 0, 2412, 0, 2412, 0, 0, 0, 2727, 0, 198, 0, 2403, 0, 0]
private theorem sf58 : (List.range 81).all (fun j => fast (81*58+j) (w58[j]?.getD 0) (z58[j]?.getD 0)) = true := by decide
private theorem s58 : shard 58 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf58) j hj)
private def w59 : Array Nat := #[0, 0, 2673, 0, 2352, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 0, 0, 0, 2367, 2673, 0, 0, 0, 0, 2682, 0, 2277, 0, 0, 675, 0, 567, 0, 0, 0, 0, 2835, 567, 0, 0, 0, 0, 2844, 0, 2844, 0, 0, 0, 2835, 0, 684, 0, 2835, 0, 0, 4860, 0, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 2727, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 2844]
private def z59 : Array Nat := #[0, 0, 2592, 0, 2595, 0, 2349, 0, 0, 0, 2358, 0, 2277, 0, 0, 0, 0, 2610, 2673, 0, 0, 0, 0, 2358, 0, 2358, 0, 0, 675, 0, 675, 0, 0, 0, 0, 2403, 675, 0, 0, 0, 0, 2844, 0, 2412, 0, 0, 0, 2601, 0, 2871, 0, 2835, 0, 0, 4860, 0, 0, 0, 0, 2646, 0, 2376, 0, 0, 0, 2646, 0, 2844, 0, 2646, 0, 0, 0, 2646, 0, 2835, 0, 0, 0, 0, 2385]
private theorem sf59 : (List.range 81).all (fun j => fast (81*59+j) (w59[j]?.getD 0) (z59[j]?.getD 0)) = true := by decide
private theorem s59 : shard 59 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf59) j hj)
private def w60 : Array Nat := #[4374, 0, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 2673, 0, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 2682, 0, 0, 2430, 0, 2244, 0, 2430, 0, 0, 0, 2439, 0, 2439, 0, 0, 0, 0, 2259, 2430, 0, 0, 0, 0, 2439, 0, 2709, 0, 0, 513, 0, 513, 0, 0, 0, 0, 2727, 513, 0, 0, 0, 0, 2736, 0, 2736, 0, 0, 0, 2727, 0, 522, 0, 2727, 0, 0]
private def z60 : Array Nat := #[0, 0, 0, 0, 0, 249, 0, 4377, 0, 0, 0, 4392, 0, 2682, 0, 2682, 0, 0, 0, 4383, 0, 2673, 0, 0, 0, 0, 4386, 0, 0, 2241, 0, 2244, 0, 2241, 0, 0, 0, 2250, 0, 2682, 0, 0, 0, 0, 2259, 2430, 0, 0, 0, 0, 2250, 0, 2244, 0, 0, 513, 0, 513, 0, 0, 0, 0, 4431, 513, 0, 0, 0, 0, 2736, 0, 2253, 0, 0, 0, 2250, 0, 2709, 0, 2727, 0, 0]
private theorem sf60 : (List.range 81).all (fun j => fast (81*60+j) (w60[j]?.getD 0) (z60[j]?.getD 0)) = true := by decide
private theorem s60 : shard 60 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf60) j hj)
private def w61 : Array Nat := #[0, 0, 2430, 0, 2433, 0, 2430, 0, 0, 0, 2439, 0, 2439, 0, 0, 0, 0, 2448, 2430, 0, 0, 0, 0, 2439, 0, 2682, 0, 0, 405, 0, 405, 0, 0, 0, 0, 2727, 405, 0, 0, 0, 0, 2844, 0, 2844, 0, 0, 0, 2727, 0, 2601, 0, 2835, 0, 0, 4617, 0, 0, 0, 0, 2700, 0, 2700, 0, 0, 0, 2700, 0, 2844, 0, 2700, 0, 0, 0, 2700, 0, 2835, 0, 0, 0, 0, 2709]
private def z61 : Array Nat := #[0, 0, 2430, 0, 168, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 0, 0, 0, 4395, 2430, 0, 0, 0, 0, 2682, 0, 2358, 0, 0, 216, 0, 2592, 0, 0, 0, 0, 2727, 405, 0, 0, 0, 0, 2736, 0, 2421, 0, 0, 0, 2727, 0, 684, 0, 2727, 0, 0, 4617, 0, 0, 0, 0, 2700, 0, 2700, 0, 0, 0, 2484, 0, 2709, 0, 2700, 0, 0, 0, 2700, 0, 2808, 0, 0, 0, 0, 2709]
private theorem sf61 : (List.range 81).all (fun j => fast (81*61+j) (w61[j]?.getD 0) (z61[j]?.getD 0)) = true := by decide
private theorem s61 : shard 61 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf61) j hj)
private def w62 : Array Nat := #[0, 567, 0, 567, 0, 0, 0, 0, 2835, 567, 0, 0, 0, 0, 2844, 0, 2844, 0, 0, 0, 2835, 0, 576, 0, 2835, 0, 0, 4617, 0, 0, 0, 0, 2592, 0, 2592, 0, 0, 0, 2592, 0, 2763, 0, 2592, 0, 0, 0, 2592, 0, 2754, 0, 0, 0, 0, 2601, 0, 0, 2592, 0, 2595, 0, 2592, 0, 0, 0, 2601, 0, 2763, 0, 0, 0, 0, 2610, 2592, 0, 0, 0, 0, 2601, 0, 2601, 0]
private def z62 : Array Nat := #[0, 2592, 0, 567, 0, 0, 0, 0, 411, 405, 0, 0, 0, 0, 2844, 0, 2844, 0, 0, 0, 4869, 0, 2361, 0, 2835, 0, 0, 4455, 0, 0, 0, 0, 2592, 0, 2403, 0, 0, 0, 2601, 0, 2871, 0, 2592, 0, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 2412, 0, 0, 2403, 0, 2379, 0, 2592, 0, 0, 0, 2601, 0, 2601, 0, 0, 0, 0, 2394, 2592, 0, 0, 0, 0, 2601, 0, 2385, 0]
private theorem sf62 : (List.range 81).all (fun j => fast (81*62+j) (w62[j]?.getD 0) (z62[j]?.getD 0)) = true := by decide
private theorem s62 : shard 62 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf62) j hj)
private def w63 : Array Nat := #[0, 2187, 0, 2187, 0, 0, 0, 0, 5106, 2187, 0, 0, 0, 0, 2205, 0, 5121, 0, 0, 0, 2196, 0, 2196, 0, 2196, 0, 0, 2187, 0, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 2970, 0, 2979, 0, 2970, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 0, 3654, 0, 0, 2241, 0, 2973, 0, 2241, 0, 0, 0, 2250, 0, 2250, 0, 0, 0, 0, 2988, 2241, 0, 0, 0, 0, 2250, 0, 2979, 0]
private def z63 : Array Nat := #[0, 5103, 0, 2187, 0, 0, 0, 0, 1461, 1458, 0, 0, 0, 0, 5121, 0, 5121, 0, 0, 0, 5112, 0, 5112, 0, 5112, 0, 0, 5103, 0, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 3654, 0, 2979, 0, 2970, 0, 0, 0, 2970, 0, 5112, 0, 0, 0, 0, 5844, 0, 0, 5157, 0, 5160, 0, 2970, 0, 0, 0, 2979, 0, 2979, 0, 0, 0, 0, 5175, 2241, 0, 0, 0, 0, 2979, 0, 5160, 0]
private theorem sf63 : (List.range 81).all (fun j => fast (81*63+j) (w63[j]?.getD 0) (z63[j]?.getD 0)) = true := by decide
private theorem s63 : shard 63 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf63) j hj)
private def w64 : Array Nat := #[2187, 0, 0, 0, 0, 3078, 0, 3078, 0, 0, 0, 3654, 0, 3087, 0, 3078, 0, 0, 0, 3078, 0, 3078, 0, 0, 0, 0, 3654, 0, 0, 5265, 0, 945, 0, 2349, 0, 0, 0, 945, 0, 945, 0, 0, 0, 0, 5283, 2349, 0, 0, 0, 0, 2358, 0, 3087, 0, 0, 5265, 0, 2349, 0, 0, 0, 0, 3699, 1620, 0, 0, 0, 0, 3132, 0, 3132, 0, 0, 0, 3699, 0, 3132, 0, 3699, 0, 0]
private def z64 : Array Nat := #[2187, 0, 0, 0, 0, 3648, 0, 5106, 0, 0, 0, 3654, 0, 3087, 0, 5121, 0, 0, 0, 5112, 0, 5193, 0, 0, 0, 0, 3648, 0, 0, 1620, 0, 945, 0, 5265, 0, 0, 0, 945, 0, 2358, 0, 0, 0, 0, 2988, 1620, 0, 0, 0, 0, 5274, 0, 5274, 0, 0, 1620, 0, 1620, 0, 0, 0, 0, 5835, 1620, 0, 0, 0, 0, 3141, 0, 3141, 0, 0, 0, 3699, 0, 3132, 0, 3132, 0, 0]
private theorem sf64 : (List.range 81).all (fun j => fast (81*64+j) (w64[j]?.getD 0) (z64[j]?.getD 0)) = true := by decide
private theorem s64 : shard 64 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf64) j hj)
private def w65 : Array Nat := #[0, 0, 2349, 0, 2352, 0, 2349, 0, 0, 0, 2358, 0, 2358, 0, 0, 0, 0, 2367, 2349, 0, 0, 0, 0, 2358, 0, 2358, 0, 0, 5184, 0, 2268, 0, 0, 0, 0, 3807, 5184, 0, 0, 0, 0, 3132, 0, 3132, 0, 0, 0, 3807, 0, 3132, 0, 3807, 0, 0, 5184, 0, 0, 0, 0, 3105, 0, 3105, 0, 0, 0, 3132, 0, 3114, 0, 3105, 0, 0, 0, 3105, 0, 3051, 0, 0, 0, 0, 3816]
private def z65 : Array Nat := #[0, 0, 1620, 0, 5268, 0, 2349, 0, 0, 0, 2358, 0, 2358, 0, 0, 0, 0, 5283, 2349, 0, 0, 0, 0, 2358, 0, 3087, 0, 0, 1647, 0, 5184, 0, 0, 0, 0, 3807, 1539, 0, 0, 0, 0, 3816, 0, 3132, 0, 0, 0, 3807, 0, 5193, 0, 3807, 0, 0, 1539, 0, 0, 0, 0, 3132, 0, 3105, 0, 0, 0, 3816, 0, 3060, 0, 3132, 0, 0, 0, 3132, 0, 3051, 0, 0, 0, 0, 3816]
private theorem sf65 : (List.range 81).all (fun j => fast (81*65+j) (w65[j]?.getD 0) (z65[j]?.getD 0)) = true := by decide
private theorem s65 : shard 65 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf65) j hj)
private def w66 : Array Nat := #[2187, 0, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 3654, 0, 3411, 0, 3402, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 0, 3654, 0, 0, 5589, 0, 1269, 0, 3402, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 5607, 2673, 0, 0, 0, 0, 3411, 0, 5598, 0, 0, 5589, 0, 2673, 0, 0, 0, 0, 3699, 5589, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 3699, 0, 3456, 0, 3699, 0, 0]
private def z66 : Array Nat := #[1458, 0, 0, 0, 0, 1464, 0, 1461, 0, 0, 0, 3654, 0, 3411, 0, 3654, 0, 0, 0, 5112, 0, 3402, 0, 0, 0, 0, 3654, 0, 0, 1512, 0, 3456, 0, 5589, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 5175, 5589, 0, 0, 0, 0, 5598, 0, 2979, 0, 0, 1485, 0, 5589, 0, 0, 0, 0, 3699, 1944, 0, 0, 0, 0, 3708, 0, 5148, 0, 0, 0, 3699, 0, 3456, 0, 3699, 0, 0]
private theorem sf66 : (List.range 81).all (fun j => fast (81*66+j) (w66[j]?.getD 0) (z66[j]?.getD 0)) = true := by decide
private theorem s66 : shard 66 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf66) j hj)
private def w67 : Array Nat := #[0, 0, 2673, 0, 1377, 0, 2673, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 3420, 2673, 0, 0, 0, 0, 2682, 0, 3411, 0, 0, 5670, 0, 5670, 0, 0, 0, 0, 4131, 5670, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 4131, 0, 3564, 0, 4131, 0, 0, 2673, 0, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 3429, 0, 3573, 0, 3429, 0, 0, 0, 3429, 0, 3564, 0, 0, 0, 0, 4140]
private def z67 : Array Nat := #[0, 0, 5589, 0, 1377, 0, 3402, 0, 0, 0, 3411, 0, 1377, 0, 0, 0, 0, 5607, 2673, 0, 0, 0, 0, 3411, 0, 5274, 0, 0, 5508, 0, 5670, 0, 0, 0, 0, 3699, 1863, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 4131, 0, 3456, 0, 3807, 0, 0, 5589, 0, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 4140, 0, 3438, 0, 3429, 0, 0, 0, 3429, 0, 3456, 0, 0, 0, 0, 3681]
private theorem sf67 : (List.range 81).all (fun j => fast (81*67+j) (w67[j]?.getD 0) (z67[j]?.getD 0)) = true := by decide
private theorem s67 : shard 67 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf67) j hj)
private def w68 : Array Nat := #[0, 5589, 0, 2673, 0, 0, 0, 0, 3807, 2673, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 3807, 0, 3564, 0, 3807, 0, 0, 5589, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 3456, 0, 3492, 0, 3564, 0, 0, 0, 3564, 0, 3483, 0, 0, 0, 0, 3735, 0, 0, 5751, 0, 1404, 0, 2835, 0, 0, 0, 1404, 0, 1404, 0, 0, 0, 0, 3618, 2835, 0, 0, 0, 0, 3618, 0, 3618, 0]
private def z68 : Array Nat := #[0, 5589, 0, 5589, 0, 0, 0, 0, 3807, 5589, 0, 0, 0, 0, 3573, 0, 3816, 0, 0, 0, 5841, 0, 3564, 0, 3564, 0, 0, 5589, 0, 0, 0, 0, 3456, 0, 3132, 0, 0, 0, 3816, 0, 3573, 0, 3456, 0, 0, 0, 3456, 0, 3564, 0, 0, 0, 0, 3816, 0, 0, 2106, 0, 1404, 0, 5751, 0, 0, 0, 1404, 0, 1350, 0, 0, 0, 0, 3870, 2106, 0, 0, 0, 0, 3618, 0, 3618, 0]
private theorem sf68 : (List.range 81).all (fun j => fast (81*68+j) (w68[j]?.getD 0) (z68[j]?.getD 0)) = true := by decide
private theorem s68 : shard 68 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf68) j hj)
private def w69 : Array Nat := #[0, 0, 5589, 0, 5592, 0, 2673, 0, 0, 0, 2682, 0, 2682, 0, 0, 0, 0, 5607, 2673, 0, 0, 0, 0, 2682, 0, 3411, 0, 0, 5346, 0, 2430, 0, 0, 0, 0, 4131, 2430, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 4131, 0, 3456, 0, 4131, 0, 0, 2430, 0, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 3213, 0, 3438, 0, 3429, 0, 0, 0, 3429, 0, 3429, 0, 0, 0, 0, 4140]
private def z69 : Array Nat := #[0, 0, 1944, 0, 978, 0, 5589, 0, 0, 0, 5598, 0, 2682, 0, 0, 0, 0, 1479, 1944, 0, 0, 0, 0, 5598, 0, 5598, 0, 0, 5346, 0, 5346, 0, 0, 0, 0, 5835, 5346, 0, 0, 0, 0, 4140, 0, 3465, 0, 0, 0, 5841, 0, 3456, 0, 4131, 0, 0, 5346, 0, 0, 0, 0, 3213, 0, 1488, 0, 0, 0, 3708, 0, 3438, 0, 3213, 0, 0, 0, 3213, 0, 3213, 0, 0, 0, 0, 3702]
private theorem sf69 : (List.range 81).all (fun j => fast (81*69+j) (w69[j]?.getD 0) (z69[j]?.getD 0)) = true := by decide
private theorem s69 : shard 69 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf69) j hj)
private def w70 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 4131, 2430, 0, 0, 0, 0, 4140, 0, 4140, 0, 0, 0, 4131, 0, 3564, 0, 4131, 0, 0, 2430, 0, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 3213, 0, 3330, 0, 3321, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 0, 4140, 0, 0, 2106, 0, 1404, 0, 5751, 0, 0, 0, 1404, 0, 1404, 0, 0, 0, 0, 4194, 2106, 0, 0, 0, 0, 3618, 0, 3618, 0]
private def z70 : Array Nat := #[0, 5346, 0, 5670, 0, 0, 0, 0, 4131, 2430, 0, 0, 0, 0, 4140, 0, 5283, 0, 0, 0, 4131, 0, 5679, 0, 4131, 0, 0, 5346, 0, 0, 0, 0, 3213, 0, 3456, 0, 0, 0, 3213, 0, 3330, 0, 3213, 0, 0, 0, 3213, 0, 3321, 0, 0, 0, 0, 3816, 0, 0, 1971, 0, 1404, 0, 2106, 0, 0, 0, 1188, 0, 1188, 0, 0, 0, 0, 5634, 2106, 0, 0, 0, 0, 2115, 0, 3438, 0]
private theorem sf70 : (List.range 81).all (fun j => fast (81*70+j) (w70[j]?.getD 0) (z70[j]?.getD 0)) = true := by decide
private theorem s70 : shard 70 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf70) j hj)
private def w71 : Array Nat := #[2430, 0, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 3321, 0, 3492, 0, 3321, 0, 0, 0, 3321, 0, 3483, 0, 0, 0, 0, 4140, 0, 0, 2025, 0, 1350, 0, 5670, 0, 0, 0, 1350, 0, 1350, 0, 0, 0, 0, 3618, 5670, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 2025, 0, 5670, 0, 0, 0, 0, 4293, 2025, 0, 0, 0, 0, 3375, 0, 3591, 0, 0, 0, 4293, 0, 3591, 0, 4293, 0, 0]
private def z71 : Array Nat := #[5346, 0, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 4140, 0, 3330, 0, 3321, 0, 0, 0, 3321, 0, 5598, 0, 0, 0, 0, 3816, 0, 0, 5508, 0, 1350, 0, 3321, 0, 0, 0, 1188, 0, 1350, 0, 0, 0, 0, 4302, 2025, 0, 0, 0, 0, 3330, 0, 3618, 0, 0, 5508, 0, 2025, 0, 0, 0, 0, 3861, 1863, 0, 0, 0, 0, 3375, 0, 3375, 0, 0, 0, 4185, 0, 3375, 0, 4293, 0, 0]
private theorem sf71 : (List.range 81).all (fun j => fast (81*71+j) (w71[j]?.getD 0) (z71[j]?.getD 0)) = true := by decide
private theorem s71 : shard 71 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf71) j hj)
private def w72 : Array Nat := #[2187, 0, 0, 0, 0, 4380, 0, 4377, 0, 0, 0, 4392, 0, 4395, 0, 2205, 0, 0, 0, 2196, 0, 2196, 0, 0, 0, 0, 750, 0, 0, 5103, 0, 2241, 0, 5103, 0, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 5121, 5103, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 2214, 0, 2214, 0, 0, 0, 0, 2970, 2214, 0, 0, 0, 0, 2979, 0, 2979, 0, 0, 0, 2970, 0, 2223, 0, 2970, 0, 0]
private def z72 : Array Nat := #[4374, 0, 0, 0, 0, 735, 0, 732, 0, 0, 0, 747, 0, 5124, 0, 4392, 0, 0, 0, 4383, 0, 2196, 0, 0, 0, 0, 4389, 0, 0, 5103, 0, 2241, 0, 5103, 0, 0, 0, 783, 0, 2241, 0, 0, 0, 0, 5121, 3645, 0, 0, 0, 0, 5112, 0, 5106, 0, 0, 756, 0, 2214, 0, 0, 0, 0, 2970, 783, 0, 0, 0, 0, 2979, 0, 759, 0, 0, 0, 2970, 0, 2223, 0, 2970, 0, 0]
private theorem sf72 : (List.range 81).all (fun j => fast (81*72+j) (w72[j]?.getD 0) (z72[j]?.getD 0)) = true := by decide
private theorem s72 : shard 72 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf72) j hj)
private def w73 : Array Nat := #[0, 0, 5103, 0, 2349, 0, 5103, 0, 0, 0, 891, 0, 2349, 0, 0, 0, 0, 5121, 3645, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 891, 0, 2349, 0, 0, 0, 0, 3078, 891, 0, 0, 0, 0, 3087, 0, 3087, 0, 0, 0, 3078, 0, 2358, 0, 3078, 0, 0, 4536, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 945, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 2979]
private def z73 : Array Nat := #[0, 0, 3645, 0, 891, 0, 891, 0, 0, 0, 891, 0, 2358, 0, 0, 0, 0, 5121, 3645, 0, 0, 0, 0, 900, 0, 909, 0, 0, 891, 0, 891, 0, 0, 0, 0, 2970, 891, 0, 0, 0, 0, 3087, 0, 3087, 0, 0, 0, 5112, 0, 927, 0, 3078, 0, 0, 891, 0, 0, 0, 0, 945, 0, 3132, 0, 0, 0, 945, 0, 2412, 0, 945, 0, 0, 0, 945, 0, 2403, 0, 0, 0, 0, 963]
private theorem sf73 : (List.range 81).all (fun j => fast (81*73+j) (w73[j]?.getD 0) (z73[j]?.getD 0)) = true := by decide
private theorem s73 : shard 73 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf73) j hj)
private def w74 : Array Nat := #[0, 810, 0, 2268, 0, 0, 0, 0, 3078, 810, 0, 0, 0, 0, 3087, 0, 3087, 0, 0, 0, 3078, 0, 2277, 0, 3078, 0, 0, 4455, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 2403, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 3087, 0, 0, 5265, 0, 2376, 0, 5265, 0, 0, 0, 2376, 0, 2376, 0, 0, 0, 0, 3132, 3807, 0, 0, 0, 0, 3132, 0, 3132, 0]
private def z74 : Array Nat := #[0, 810, 0, 810, 0, 0, 0, 0, 3078, 810, 0, 0, 0, 0, 828, 0, 3087, 0, 0, 0, 5112, 0, 2358, 0, 828, 0, 0, 810, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 3087, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 4464, 0, 0, 0, 0, 3087, 0, 0, 5157, 0, 2376, 0, 3807, 0, 0, 0, 864, 0, 864, 0, 0, 0, 0, 3132, 3807, 0, 0, 0, 0, 3816, 0, 3132, 0]
private theorem sf74 : (List.range 81).all (fun j => fast (81*74+j) (w74[j]?.getD 0) (z74[j]?.getD 0)) = true := by decide
private theorem s74 : shard 74 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf74) j hj)
private def w75 : Array Nat := #[0, 0, 5103, 0, 2673, 0, 5103, 0, 0, 0, 1215, 0, 2673, 0, 0, 0, 0, 5121, 3645, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 1215, 0, 2673, 0, 0, 0, 0, 3402, 1215, 0, 0, 0, 0, 3411, 0, 3411, 0, 0, 0, 3402, 0, 2709, 0, 3402, 0, 0, 4860, 0, 0, 0, 0, 2727, 0, 3456, 0, 0, 0, 1269, 0, 2736, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 2979]
private def z75 : Array Nat := #[0, 0, 1215, 0, 5106, 0, 3645, 0, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 5121, 3645, 0, 0, 0, 0, 3654, 0, 5112, 0, 0, 1242, 0, 1242, 0, 0, 0, 0, 2970, 1215, 0, 0, 0, 0, 3411, 0, 2979, 0, 0, 0, 5112, 0, 2250, 0, 3402, 0, 0, 1215, 0, 0, 0, 0, 3456, 0, 759, 0, 0, 0, 1269, 0, 2982, 0, 3456, 0, 0, 0, 3456, 0, 2727, 0, 0, 0, 0, 2979]
private theorem sf75 : (List.range 81).all (fun j => fast (81*75+j) (w75[j]?.getD 0) (z75[j]?.getD 0)) = true := by decide
private theorem s75 : shard 75 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf75) j hj)
private def w76 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 3402, 2673, 0, 0, 0, 0, 3411, 0, 3411, 0, 0, 0, 3402, 0, 2682, 0, 3402, 0, 0, 4941, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1377, 0, 2844, 0, 1377, 0, 0, 0, 1377, 0, 2835, 0, 0, 0, 0, 3411, 0, 0, 5589, 0, 1377, 0, 5589, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 3456, 5589, 0, 0, 0, 0, 3456, 0, 3456, 0]
private def z76 : Array Nat := #[0, 891, 0, 2673, 0, 0, 0, 0, 3402, 1215, 0, 0, 0, 0, 3411, 0, 3087, 0, 0, 0, 3402, 0, 900, 0, 3402, 0, 0, 5670, 0, 0, 0, 0, 1377, 0, 945, 0, 0, 0, 1269, 0, 3573, 0, 1377, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 5274, 0, 0, 5589, 0, 1377, 0, 5589, 0, 0, 0, 1242, 0, 1377, 0, 0, 0, 0, 3456, 4131, 0, 0, 0, 0, 3456, 0, 3132, 0]
private theorem sf76 : (List.range 81).all (fun j => fast (81*76+j) (w76[j]?.getD 0) (z76[j]?.getD 0)) = true := by decide
private theorem s76 : shard 76 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf76) j hj)
private def w77 : Array Nat := #[2673, 0, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 1377, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 3087, 0, 0, 5589, 0, 1296, 0, 5589, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 3564, 5589, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 3564, 1296, 0, 0, 0, 0, 3573, 0, 3573, 0, 0, 0, 3564, 0, 1305, 0, 3564, 0, 0]
private def z77 : Array Nat := #[4860, 0, 0, 0, 0, 1377, 0, 3564, 0, 0, 0, 1377, 0, 2844, 0, 1377, 0, 0, 0, 1377, 0, 2835, 0, 0, 0, 0, 3087, 0, 0, 5589, 0, 1404, 0, 5184, 0, 0, 0, 1404, 0, 1296, 0, 0, 0, 0, 3573, 5589, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 1377, 0, 1296, 0, 0, 0, 0, 3132, 1377, 0, 0, 0, 0, 3573, 0, 3573, 0, 0, 0, 3456, 0, 846, 0, 3564, 0, 0]
private theorem sf77 : (List.range 81).all (fun j => fast (81*77+j) (w77[j]?.getD 0) (z77[j]?.getD 0)) = true := by decide
private theorem s77 : shard 77 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf77) j hj)
private def w78 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 3402, 2430, 0, 0, 0, 0, 3411, 0, 3411, 0, 0, 0, 3402, 0, 2439, 0, 3402, 0, 0, 2430, 0, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 1269, 0, 2736, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 3411, 0, 0, 5589, 0, 2700, 0, 5589, 0, 0, 0, 1242, 0, 2700, 0, 0, 0, 0, 3456, 5589, 0, 0, 0, 0, 3456, 0, 3456, 0]
private def z78 : Array Nat := #[0, 1215, 0, 2430, 0, 0, 0, 0, 978, 972, 0, 0, 0, 0, 3411, 0, 3411, 0, 0, 0, 3654, 0, 5115, 0, 3402, 0, 0, 4617, 0, 0, 0, 0, 1269, 0, 3456, 0, 0, 0, 1269, 0, 2736, 0, 1269, 0, 0, 0, 1269, 0, 2727, 0, 0, 0, 0, 5598, 0, 0, 1242, 0, 1242, 0, 5589, 0, 0, 0, 1242, 0, 2484, 0, 0, 0, 0, 3465, 3699, 0, 0, 0, 0, 3456, 0, 3456, 0]
private theorem sf78 : (List.range 81).all (fun j => fast (81*78+j) (w78[j]?.getD 0) (z78[j]?.getD 0)) = true := by decide
private theorem s78 : shard 78 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf78) j hj)
private def w79 : Array Nat := #[2430, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 1377, 0, 2844, 0, 1377, 0, 0, 0, 1377, 0, 2835, 0, 0, 0, 0, 3411, 0, 0, 5346, 0, 2592, 0, 5346, 0, 0, 0, 1134, 0, 2592, 0, 0, 0, 0, 3456, 5346, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 1134, 0, 2592, 0, 0, 0, 0, 3429, 1134, 0, 0, 0, 0, 3573, 0, 3573, 0, 0, 0, 3429, 0, 2601, 0, 3564, 0, 0]
private def z79 : Array Nat := #[2430, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 3411, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 4950, 0, 0, 0, 0, 3411, 0, 0, 5346, 0, 1404, 0, 5670, 0, 0, 0, 1134, 0, 1134, 0, 0, 0, 0, 3456, 5670, 0, 0, 0, 0, 5679, 0, 3456, 0, 0, 1134, 0, 1134, 0, 0, 0, 0, 3429, 1134, 0, 0, 0, 0, 3465, 0, 3438, 0, 0, 0, 3213, 0, 1386, 0, 3456, 0, 0]
private theorem sf79 : (List.range 81).all (fun j => fast (81*79+j) (w79[j]?.getD 0) (z79[j]?.getD 0)) = true := by decide
private theorem s79 : shard 79 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf79) j hj)
private def w80 : Array Nat := #[0, 0, 5589, 0, 1296, 0, 5589, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 3564, 5589, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 1053, 0, 2511, 0, 0, 0, 0, 3321, 1053, 0, 0, 0, 0, 3492, 0, 3492, 0, 0, 0, 3321, 0, 1305, 0, 3483, 0, 0, 1296, 0, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 1404, 0, 2871, 0, 2862, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 0, 3618]
private def z80 : Array Nat := #[0, 0, 5589, 0, 1296, 0, 5589, 0, 0, 0, 1134, 0, 1296, 0, 0, 0, 0, 3573, 4131, 0, 0, 0, 0, 5598, 0, 3564, 0, 0, 1161, 0, 1296, 0, 0, 0, 0, 3321, 1053, 0, 0, 0, 0, 3330, 0, 3573, 0, 0, 0, 3321, 0, 1332, 0, 3321, 0, 0, 4779, 0, 0, 0, 0, 1350, 0, 1404, 0, 0, 0, 1188, 0, 2871, 0, 1350, 0, 0, 0, 1350, 0, 1350, 0, 0, 0, 0, 3618]
private theorem sf80 : (List.range 81).all (fun j => fast (81*80+j) (w80[j]?.getD 0) (z80[j]?.getD 0)) = true := by decide
private theorem s80 : shard 80 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf80) j hj)
private def w81 : Array Nat := #[0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 18, 0, 21, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 6582, 0, 0, 13122, 0, 6615, 0, 13122, 0, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 6633, 13122, 0, 0, 0, 0, 13131, 0, 6633, 0, 0, 6588, 0, 6588, 0, 0, 0, 0, 13179, 6588, 0, 0, 0, 0, 6606, 0, 6606, 0, 0, 0, 13131, 0, 6597, 0, 13131, 0, 0]
private def z81 : Array Nat := #[0, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 0, 6579, 0, 15, 0, 18, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 15, 0, 0, 6615, 0, 6621, 0, 0, 0, 0, 0, 6615, 0, 45, 0, 0, 0, 0, 6618, 13122, 0, 0, 0, 0, 6633, 0, 6618, 0, 0, 6588, 0, 0, 0, 0, 0, 0, 6621, 6615, 0, 0, 0, 0, 6606, 0, 6591, 0, 0, 0, 6606, 0, 6609, 0, 6606, 0, 0]
private theorem sf81 : (List.range 81).all (fun j => fast (81*81+j) (w81[j]?.getD 0) (z81[j]?.getD 0)) = true := by decide
private theorem s81 : shard 81 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf81) j hj)
private def w82 : Array Nat := #[0, 0, 13122, 0, 6723, 0, 13122, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 13140, 13122, 0, 0, 0, 0, 13131, 0, 6732, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 13125, 6723, 0, 0, 0, 0, 6741, 0, 6741, 0, 0, 0, 13131, 0, 6732, 0, 13293, 0, 0, 162, 0, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 6777, 0, 6786, 0, 6777, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 6795]
private def z82 : Array Nat := #[0, 0, 13122, 0, 6723, 0, 6723, 0, 0, 0, 6723, 0, 99, 0, 0, 0, 0, 6741, 13122, 0, 0, 0, 0, 6732, 0, 6741, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 13179, 6723, 0, 0, 0, 0, 6741, 0, 6768, 0, 0, 0, 13158, 0, 6759, 0, 6741, 0, 0, 6723, 0, 0, 0, 0, 6777, 0, 30, 0, 0, 0, 6777, 0, 6768, 0, 6777, 0, 0, 0, 6777, 0, 171, 0, 0, 0, 0, 6795]
private theorem sf82 : (List.range 81).all (fun j => fast (81*82+j) (w82[j]?.getD 0) (z82[j]?.getD 0)) = true := by decide
private theorem s82 : shard 82 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf82) j hj)
private def w83 : Array Nat := #[0, 6642, 0, 6642, 0, 0, 0, 0, 13125, 6642, 0, 0, 0, 0, 6660, 0, 6660, 0, 0, 0, 13131, 0, 6651, 0, 13293, 0, 0, 81, 0, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 6777, 0, 6714, 0, 6777, 0, 0, 0, 6777, 0, 90, 0, 0, 0, 0, 13293, 0, 0, 13284, 0, 6750, 0, 13284, 0, 0, 0, 6750, 0, 6696, 0, 0, 0, 0, 13302, 13284, 0, 0, 0, 0, 13293, 0, 13293, 0]
private def z83 : Array Nat := #[0, 6642, 0, 6642, 0, 0, 0, 0, 6648, 6642, 0, 0, 0, 0, 6660, 0, 6726, 0, 0, 0, 13293, 0, 6744, 0, 6660, 0, 0, 6642, 0, 0, 0, 0, 60, 0, 6753, 0, 0, 0, 13293, 0, 6780, 0, 207, 0, 0, 0, 198, 0, 90, 0, 0, 0, 0, 6795, 0, 0, 6696, 0, 6753, 0, 13284, 0, 0, 0, 6696, 0, 6696, 0, 0, 0, 0, 6768, 13284, 0, 0, 0, 0, 13293, 0, 6768, 0]
private theorem sf83 : (List.range 81).all (fun j => fast (81*83+j) (w83[j]?.getD 0) (z83[j]?.getD 0)) = true := by decide
private theorem s83 : shard 83 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf83) j hj)
private def w84 : Array Nat := #[0, 0, 13122, 0, 7047, 0, 13122, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 13140, 13122, 0, 0, 0, 0, 13131, 0, 13131, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 13368, 7047, 0, 0, 0, 0, 7065, 0, 7092, 0, 0, 0, 13131, 0, 7083, 0, 13131, 0, 0, 486, 0, 0, 0, 0, 7101, 0, 7050, 0, 0, 0, 7101, 0, 7092, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 13185]
private def z84 : Array Nat := #[0, 0, 7047, 0, 249, 0, 13122, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 7053, 13122, 0, 0, 0, 0, 13131, 0, 7050, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 7053, 7047, 0, 0, 0, 0, 7092, 0, 6618, 0, 0, 0, 13185, 0, 6636, 0, 13158, 0, 0, 7047, 0, 0, 0, 0, 303, 0, 6591, 0, 0, 0, 7101, 0, 6609, 0, 45, 0, 0, 0, 36, 0, 495, 0, 0, 0, 0, 6879]
private theorem sf84 : (List.range 81).all (fun j => fast (81*84+j) (w84[j]?.getD 0) (z84[j]?.getD 0)) = true := by decide
private theorem s84 : shard 84 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf84) j hj)
private def w85 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 13125, 7047, 0, 0, 0, 0, 7065, 0, 6741, 0, 0, 0, 13131, 0, 6732, 0, 13131, 0, 0, 567, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 13293, 0, 0, 13608, 0, 7209, 0, 13608, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7227, 13608, 0, 0, 0, 0, 13617, 0, 13293, 0]
private def z85 : Array Nat := #[0, 6723, 0, 7209, 0, 0, 0, 0, 13368, 7047, 0, 0, 0, 0, 6741, 0, 6741, 0, 0, 0, 13131, 0, 6732, 0, 13293, 0, 0, 405, 0, 0, 0, 0, 7209, 0, 6777, 0, 0, 0, 7101, 0, 7254, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 6795, 0, 0, 13149, 0, 7209, 0, 7209, 0, 0, 0, 7074, 0, 7209, 0, 0, 0, 0, 13167, 13608, 0, 0, 0, 0, 7218, 0, 6759, 0]
private theorem sf85 : (List.range 81).all (fun j => fast (81*85+j) (w85[j]?.getD 0) (z85[j]?.getD 0)) = true := by decide
private theorem s85 : shard 85 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf85) j hj)
private def w86 : Array Nat := #[486, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 13293, 0, 0, 7128, 0, 7128, 0, 13203, 0, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 13545, 13608, 0, 0, 0, 0, 13212, 0, 13320, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 13530, 7128, 0, 0, 0, 0, 7146, 0, 7227, 0, 0, 0, 13293, 0, 7137, 0, 13212, 0, 0]
private def z86 : Array Nat := #[486, 0, 0, 0, 0, 7209, 0, 408, 0, 0, 0, 7209, 0, 7212, 0, 7209, 0, 0, 0, 7209, 0, 90, 0, 0, 0, 0, 13293, 0, 0, 13527, 0, 7236, 0, 13311, 0, 0, 0, 7236, 0, 7128, 0, 0, 0, 0, 7254, 7128, 0, 0, 0, 0, 13320, 0, 13320, 0, 0, 7209, 0, 7128, 0, 0, 0, 0, 13584, 7209, 0, 0, 0, 0, 7227, 0, 6687, 0, 0, 0, 13536, 0, 6678, 0, 13293, 0, 0]
private theorem sf86 : (List.range 81).all (fun j => fast (81*86+j) (w86[j]?.getD 0) (z86[j]?.getD 0)) = true := by decide
private theorem s86 : shard 86 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf86) j hj)
private def w87 : Array Nat := #[0, 6804, 0, 6804, 0, 0, 0, 0, 13125, 6804, 0, 0, 0, 0, 6822, 0, 7065, 0, 0, 0, 13131, 0, 7056, 0, 13131, 0, 0, 243, 0, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 7101, 0, 7110, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 7119, 0, 0, 7074, 0, 7074, 0, 13608, 0, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 7092, 13608, 0, 0, 0, 0, 13617, 0, 7083, 0]
private def z87 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 6810, 6804, 0, 0, 0, 0, 7065, 0, 6807, 0, 0, 0, 13131, 0, 6810, 0, 7065, 0, 0, 243, 0, 0, 0, 0, 7101, 0, 57, 0, 0, 0, 7101, 0, 7104, 0, 7101, 0, 0, 0, 7101, 0, 522, 0, 0, 0, 0, 7119, 0, 0, 7074, 0, 7074, 0, 7074, 0, 0, 0, 7074, 0, 13617, 0, 0, 0, 0, 7092, 13176, 0, 0, 0, 0, 7083, 0, 7092, 0]
private theorem sf87 : (List.range 81).all (fun j => fast (81*87+j) (w87[j]?.getD 0) (z87[j]?.getD 0)) = true := by decide
private theorem s87 : shard 87 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf87) j hj)
private def w88 : Array Nat := #[243, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 13617, 0, 0, 13365, 0, 6966, 0, 13284, 0, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 13302, 13365, 0, 0, 0, 0, 13293, 0, 13293, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 13368, 6966, 0, 0, 0, 0, 6984, 0, 6984, 0, 0, 0, 13374, 0, 6975, 0, 13617, 0, 0]
private def z88 : Array Nat := #[243, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 13617, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 576, 0, 0, 0, 0, 13134, 0, 0, 6966, 0, 7236, 0, 13284, 0, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 6795, 13284, 0, 0, 0, 0, 13293, 0, 7245, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 13152, 6966, 0, 0, 0, 0, 6984, 0, 6768, 0, 0, 0, 13158, 0, 7218, 0, 13293, 0, 0]
private theorem sf88 : (List.range 81).all (fun j => fast (81*88+j) (w88[j]?.getD 0) (z88[j]?.getD 0)) = true := by decide
private theorem s88 : shard 88 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf88) j hj)
private def w89 : Array Nat := #[0, 0, 13608, 0, 7128, 0, 13608, 0, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 7146, 13608, 0, 0, 0, 0, 13617, 0, 7137, 0, 0, 6885, 0, 6885, 0, 0, 0, 0, 13287, 6885, 0, 0, 0, 0, 6903, 0, 7173, 0, 0, 0, 13212, 0, 7137, 0, 13212, 0, 0, 7128, 0, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 7236, 0, 7245, 0, 7236, 0, 0, 0, 7236, 0, 7182, 0, 0, 0, 0, 13779]
private def z89 : Array Nat := #[0, 0, 13284, 0, 7128, 0, 7128, 0, 0, 0, 6966, 0, 7128, 0, 0, 0, 0, 13302, 13608, 0, 0, 0, 0, 7137, 0, 13287, 0, 0, 6993, 0, 7128, 0, 0, 0, 0, 13179, 6885, 0, 0, 0, 0, 7011, 0, 7254, 0, 0, 0, 13293, 0, 7164, 0, 13320, 0, 0, 405, 0, 0, 0, 0, 7182, 0, 7236, 0, 0, 0, 7020, 0, 7173, 0, 7182, 0, 0, 0, 7182, 0, 7182, 0, 0, 0, 0, 7254]
private theorem sf89 : (List.range 81).all (fun j => fast (81*89+j) (w89[j]?.getD 0) (z89[j]?.getD 0)) = true := by decide
private theorem s89 : shard 89 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf89) j hj)
private def w90 : Array Nat := #[0, 0, 13851, 0, 13854, 0, 13851, 0, 0, 0, 13860, 0, 13860, 0, 0, 0, 0, 13869, 13851, 0, 0, 0, 0, 13860, 0, 13860, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 1461, 6615, 0, 0, 0, 0, 6633, 0, 801, 0, 0, 0, 13860, 0, 792, 0, 13860, 0, 0, 13122, 0, 0, 0, 0, 13905, 0, 13905, 0, 0, 0, 13905, 0, 13914, 0, 13905, 0, 0, 0, 13905, 0, 13905, 0, 0, 0, 0, 13914]
private def z90 : Array Nat := #[0, 0, 8019, 0, 6567, 0, 13851, 0, 0, 0, 13860, 0, 13860, 0, 0, 0, 0, 8022, 13851, 0, 0, 0, 0, 13860, 0, 8022, 0, 0, 783, 0, 13905, 0, 0, 0, 0, 8022, 6615, 0, 0, 0, 0, 801, 0, 801, 0, 0, 0, 1467, 0, 792, 0, 801, 0, 0, 1458, 0, 0, 0, 0, 13905, 0, 6591, 0, 0, 0, 8073, 0, 774, 0, 13905, 0, 0, 0, 13905, 0, 13905, 0, 0, 0, 0, 8076]
private theorem sf90 : (List.range 81).all (fun j => fast (81*90+j) (w90[j]?.getD 0) (z90[j]?.getD 0)) = true := by decide
private theorem s90 : shard 90 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf90) j hj)
private def w91 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 13125, 6723, 0, 0, 0, 0, 6741, 0, 6741, 0, 0, 0, 13131, 0, 6732, 0, 13860, 0, 0, 1539, 0, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 8181, 0, 7506, 0, 14013, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 0, 14022, 0, 0, 8181, 0, 7479, 0, 14013, 0, 0, 0, 7479, 0, 7506, 0, 0, 0, 0, 8199, 14013, 0, 0, 0, 0, 14022, 0, 14022, 0]
private def z91 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 1461, 6723, 0, 0, 0, 0, 6741, 0, 7470, 0, 0, 0, 13860, 0, 900, 0, 6741, 0, 0, 1539, 0, 0, 0, 0, 8181, 0, 7506, 0, 0, 0, 8181, 0, 14022, 0, 8181, 0, 0, 0, 8181, 0, 14013, 0, 0, 0, 0, 8199, 0, 0, 8181, 0, 7506, 0, 8181, 0, 0, 0, 7506, 0, 14022, 0, 0, 0, 0, 8199, 13905, 0, 0, 0, 0, 8190, 0, 7497, 0]
private theorem sf91 : (List.range 81).all (fun j => fast (81*91+j) (w91[j]?.getD 0) (z91[j]?.getD 0)) = true := by decide
private theorem s91 : shard 91 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf91) j hj)
private def w92 : Array Nat := #[13122, 0, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 14013, 0, 14022, 0, 14013, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 0, 14022, 0, 0, 8100, 0, 7425, 0, 13932, 0, 0, 0, 7425, 0, 7425, 0, 0, 0, 0, 8118, 13932, 0, 0, 0, 0, 13941, 0, 14022, 0, 0, 6750, 0, 6750, 0, 0, 0, 0, 14067, 6750, 0, 0, 0, 0, 14076, 0, 14076, 0, 0, 0, 14067, 0, 6759, 0, 14067, 0, 0]
private def z92 : Array Nat := #[1458, 0, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 14022, 0, 14022, 0, 14013, 0, 0, 0, 14013, 0, 819, 0, 0, 0, 0, 14022, 0, 0, 8100, 0, 7425, 0, 14013, 0, 0, 0, 7425, 0, 13941, 0, 0, 0, 0, 8226, 8100, 0, 0, 0, 0, 14022, 0, 14049, 0, 0, 6750, 0, 864, 0, 0, 0, 0, 14067, 6696, 0, 0, 0, 0, 14076, 0, 936, 0, 0, 0, 14067, 0, 14049, 0, 14067, 0, 0]
private theorem sf92 : (List.range 81).all (fun j => fast (81*92+j) (w92[j]?.getD 0) (z92[j]?.getD 0)) = true := by decide
private theorem s92 : shard 92 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf92) j hj)
private def w93 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 1461, 7047, 0, 0, 0, 0, 7065, 0, 1233, 0, 0, 0, 13131, 0, 1224, 0, 13131, 0, 0, 13365, 0, 0, 0, 0, 14337, 0, 13905, 0, 0, 0, 8505, 0, 7830, 0, 14337, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 0, 14589, 0, 0, 8505, 0, 7803, 0, 14337, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 0, 8523, 14337, 0, 0, 0, 0, 14346, 0, 13887, 0]
private def z93 : Array Nat := #[0, 7776, 0, 1215, 0, 0, 0, 0, 8022, 7047, 0, 0, 0, 0, 7794, 0, 8508, 0, 0, 0, 1467, 0, 1224, 0, 13860, 0, 0, 1701, 0, 0, 0, 0, 13905, 0, 13905, 0, 0, 0, 8505, 0, 7830, 0, 13905, 0, 0, 0, 13905, 0, 14337, 0, 0, 0, 0, 13914, 0, 0, 8505, 0, 7803, 0, 13878, 0, 0, 0, 7803, 0, 7830, 0, 0, 0, 0, 8064, 8505, 0, 0, 0, 0, 13887, 0, 13887, 0]
private theorem sf93 : (List.range 81).all (fun j => fast (81*93+j) (w93[j]?.getD 0) (z93[j]?.getD 0)) = true := by decide
private theorem s93 : shard 93 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf93) j hj)
private def w94 : Array Nat := #[13365, 0, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 14337, 0, 7938, 0, 14337, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 0, 14589, 0, 0, 14337, 0, 7938, 0, 14337, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 8199, 14337, 0, 0, 0, 0, 14346, 0, 14022, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 14391, 7209, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 14391, 0, 7992, 0, 14391, 0, 0]
private def z94 : Array Nat := #[14337, 0, 0, 0, 0, 14337, 0, 8181, 0, 0, 0, 8505, 0, 7938, 0, 14337, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 0, 8190, 0, 0, 8181, 0, 7938, 0, 8181, 0, 0, 0, 7830, 0, 7938, 0, 0, 0, 0, 8199, 14337, 0, 0, 0, 0, 8190, 0, 8217, 0, 0, 8667, 0, 7209, 0, 0, 0, 0, 8235, 8667, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 14391, 0, 7992, 0, 14067, 0, 0]
private theorem sf94 : (List.range 81).all (fun j => fast (81*94+j) (w94[j]?.getD 0) (z94[j]?.getD 0)) = true := by decide
private theorem s94 : shard 94 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf94) j hj)
private def w95 : Array Nat := #[0, 0, 14337, 0, 7857, 0, 14337, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 8118, 14337, 0, 0, 0, 0, 14346, 0, 13941, 0, 0, 7857, 0, 7128, 0, 0, 0, 0, 14499, 7128, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 14499, 0, 7992, 0, 14499, 0, 0, 1944, 0, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 8667, 0, 7965, 0, 14499, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 0, 14751]
private def z95 : Array Nat := #[0, 0, 8100, 0, 7857, 0, 8100, 0, 0, 0, 7938, 0, 7857, 0, 0, 0, 0, 8118, 14337, 0, 0, 0, 0, 8109, 0, 14022, 0, 0, 7236, 0, 7857, 0, 0, 0, 0, 14067, 8586, 0, 0, 0, 0, 14508, 0, 7992, 0, 0, 0, 8667, 0, 1413, 0, 14499, 0, 0, 1944, 0, 0, 0, 0, 8667, 0, 14040, 0, 0, 0, 8667, 0, 7911, 0, 8667, 0, 0, 0, 8667, 0, 14499, 0, 0, 0, 0, 14751]
private theorem sf95 : (List.range 81).all (fun j => fast (81*95+j) (w95[j]?.getD 0) (z95[j]?.getD 0)) = true := by decide
private theorem s95 : shard 95 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf95) j hj)
private def w96 : Array Nat := #[13122, 0, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 8505, 0, 14346, 0, 14337, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 0, 14346, 0, 0, 14094, 0, 7587, 0, 14094, 0, 0, 0, 7587, 0, 7587, 0, 0, 0, 0, 8523, 14094, 0, 0, 0, 0, 14103, 0, 14373, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 14391, 7074, 0, 0, 0, 0, 14400, 0, 14400, 0, 0, 0, 14391, 0, 7083, 0, 14391, 0, 0]
private def z96 : Array Nat := #[13122, 0, 0, 0, 0, 8505, 0, 1461, 0, 0, 0, 8505, 0, 14346, 0, 8505, 0, 0, 0, 8505, 0, 14337, 0, 0, 0, 0, 8523, 0, 0, 8505, 0, 7830, 0, 8532, 0, 0, 0, 7587, 0, 14346, 0, 0, 0, 0, 8550, 14094, 0, 0, 0, 0, 8541, 0, 7848, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 1515, 7074, 0, 0, 0, 0, 14400, 0, 7821, 0, 0, 0, 8559, 0, 1251, 0, 14391, 0, 0]
private theorem sf96 : (List.range 81).all (fun j => fast (81*96+j) (w96[j]?.getD 0) (z96[j]?.getD 0)) = true := by decide
private theorem s96 : shard 96 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf96) j hj)
private def w97 : Array Nat := #[0, 0, 14094, 0, 7695, 0, 14094, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 14112, 14094, 0, 0, 0, 0, 14103, 0, 14346, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 8667, 6966, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 8667, 0, 7992, 0, 14499, 0, 0, 13365, 0, 0, 0, 0, 8667, 0, 8667, 0, 0, 0, 8667, 0, 7965, 0, 8667, 0, 0, 0, 8667, 0, 14499, 0, 0, 0, 0, 15075]
private def z97 : Array Nat := #[0, 0, 14094, 0, 7695, 0, 14337, 0, 0, 0, 7695, 0, 14346, 0, 0, 0, 0, 8199, 14094, 0, 0, 0, 0, 14346, 0, 14022, 0, 0, 7695, 0, 1134, 0, 0, 0, 0, 8667, 6966, 0, 0, 0, 0, 8676, 0, 7992, 0, 0, 0, 8667, 0, 1143, 0, 8667, 0, 0, 1701, 0, 0, 0, 0, 8667, 0, 8667, 0, 0, 0, 14148, 0, 7749, 0, 8667, 0, 0, 0, 8667, 0, 14472, 0, 0, 0, 0, 8676]
private theorem sf97 : (List.range 81).all (fun j => fast (81*97+j) (w97[j]?.getD 0) (z97[j]?.getD 0)) = true := by decide
private theorem s97 : shard 97 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf97) j hj)
private def w98 : Array Nat := #[0, 7128, 0, 7128, 0, 0, 0, 0, 14499, 7128, 0, 0, 0, 0, 14508, 0, 14508, 0, 0, 0, 14499, 0, 7137, 0, 14499, 0, 0, 1701, 0, 0, 0, 0, 8586, 0, 8586, 0, 0, 0, 8586, 0, 7911, 0, 8586, 0, 0, 0, 8586, 0, 14418, 0, 0, 0, 0, 8595, 0, 0, 8586, 0, 7884, 0, 8586, 0, 0, 0, 7884, 0, 7884, 0, 0, 0, 0, 8604, 8586, 0, 0, 0, 0, 8595, 0, 8595, 0]
private def z98 : Array Nat := #[0, 8586, 0, 7128, 0, 0, 0, 0, 8667, 8586, 0, 0, 0, 0, 14508, 0, 14508, 0, 0, 0, 1953, 0, 7866, 0, 14499, 0, 0, 1539, 0, 0, 0, 0, 8586, 0, 8694, 0, 0, 0, 8424, 0, 7911, 0, 8586, 0, 0, 0, 8586, 0, 8586, 0, 0, 0, 0, 8703, 0, 0, 8424, 0, 7884, 0, 8586, 0, 0, 0, 7668, 0, 7668, 0, 0, 0, 0, 8685, 8586, 0, 0, 0, 0, 8595, 0, 14049, 0]
private theorem sf98 : (List.range 81).all (fun j => fast (81*98+j) (w98[j]?.getD 0) (z98[j]?.getD 0)) = true := by decide
private theorem s98 : shard 98 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf98) j hj)
private def w99 : Array Nat := #[0, 13122, 0, 13122, 0, 0, 0, 0, 732, 13122, 0, 0, 0, 0, 13140, 0, 747, 0, 0, 0, 13131, 0, 13131, 0, 13131, 0, 0, 13122, 0, 0, 0, 0, 7344, 0, 7344, 0, 0, 0, 7344, 0, 6633, 0, 7344, 0, 0, 0, 7344, 0, 13131, 0, 0, 0, 0, 13860, 0, 0, 13176, 0, 786, 0, 13176, 0, 0, 0, 13185, 0, 13185, 0, 0, 0, 0, 801, 13176, 0, 0, 0, 0, 13185, 0, 792, 0]
private def z99 : Array Nat := #[0, 729, 0, 13122, 0, 0, 0, 0, 8022, 8019, 0, 0, 0, 0, 747, 0, 747, 0, 0, 0, 738, 0, 738, 0, 738, 0, 0, 729, 0, 0, 0, 0, 8025, 0, 8049, 0, 0, 0, 13860, 0, 7347, 0, 747, 0, 0, 0, 738, 0, 738, 0, 0, 0, 0, 7362, 0, 0, 783, 0, 786, 0, 783, 0, 0, 0, 792, 0, 45, 0, 0, 0, 0, 801, 13176, 0, 0, 0, 0, 792, 0, 786, 0]
private theorem sf99 : (List.range 81).all (fun j => fast (81*99+j) (w99[j]?.getD 0) (z99[j]?.getD 0)) = true := by decide
private theorem s99 : shard 99 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf99) j hj)
private def w100 : Array Nat := #[13122, 0, 0, 0, 0, 7452, 0, 7452, 0, 0, 0, 7452, 0, 7461, 0, 7452, 0, 0, 0, 7452, 0, 13131, 0, 0, 0, 0, 13860, 0, 0, 891, 0, 6777, 0, 13284, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 909, 13284, 0, 0, 0, 0, 13293, 0, 900, 0, 0, 891, 0, 13284, 0, 0, 0, 0, 13905, 8181, 0, 0, 0, 0, 7506, 0, 7506, 0, 0, 0, 13905, 0, 7506, 0, 13905, 0, 0]
private def z100 : Array Nat := #[13122, 0, 0, 0, 0, 13854, 0, 7452, 0, 0, 0, 13860, 0, 6741, 0, 747, 0, 0, 0, 738, 0, 819, 0, 0, 0, 0, 7470, 0, 0, 7452, 0, 6777, 0, 891, 0, 0, 0, 6777, 0, 13293, 0, 0, 0, 0, 7470, 14013, 0, 0, 0, 0, 900, 0, 900, 0, 0, 8181, 0, 8181, 0, 0, 0, 0, 7506, 8181, 0, 0, 0, 0, 8199, 0, 7506, 0, 0, 0, 13905, 0, 900, 0, 900, 0, 0]
private theorem sf100 : (List.range 81).all (fun j => fast (81*100+j) (w100[j]?.getD 0) (z100[j]?.getD 0)) = true := by decide
private theorem s100 : shard 100 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf100) j hj)
private def w101 : Array Nat := #[0, 0, 13284, 0, 13287, 0, 13284, 0, 0, 0, 13293, 0, 13293, 0, 0, 0, 0, 13302, 13284, 0, 0, 0, 0, 13293, 0, 13293, 0, 0, 810, 0, 13203, 0, 0, 0, 0, 14013, 810, 0, 0, 0, 0, 14022, 0, 7506, 0, 0, 0, 14013, 0, 819, 0, 14013, 0, 0, 810, 0, 0, 0, 0, 7425, 0, 7479, 0, 0, 0, 7425, 0, 7434, 0, 7425, 0, 0, 0, 7425, 0, 7425, 0, 0, 0, 0, 14022]
private def z101 : Array Nat := #[0, 0, 14013, 0, 894, 0, 13284, 0, 0, 0, 13293, 0, 13293, 0, 0, 0, 0, 909, 13284, 0, 0, 0, 0, 13293, 0, 900, 0, 0, 8208, 0, 810, 0, 0, 0, 0, 14013, 8100, 0, 0, 0, 0, 14022, 0, 936, 0, 0, 0, 14013, 0, 819, 0, 14013, 0, 0, 8100, 0, 0, 0, 0, 7425, 0, 8184, 0, 0, 0, 7425, 0, 6687, 0, 7425, 0, 0, 0, 7425, 0, 819, 0, 0, 0, 0, 14022]
private theorem sf101 : (List.range 81).all (fun j => fast (81*101+j) (w101[j]?.getD 0) (z101[j]?.getD 0)) = true := by decide
private theorem s101 : shard 101 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf101) j hj)
private def w102 : Array Nat := #[13122, 0, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 7776, 0, 7785, 0, 7776, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 0, 13860, 0, 0, 1215, 0, 7101, 0, 1215, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 1233, 13608, 0, 0, 0, 0, 1224, 0, 1224, 0, 0, 1215, 0, 13608, 0, 0, 0, 0, 13905, 1215, 0, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 13905, 0, 7830, 0, 13905, 0, 0]
private def z102 : Array Nat := #[8019, 0, 0, 0, 0, 7776, 0, 8022, 0, 0, 0, 7776, 0, 7779, 0, 7776, 0, 0, 0, 7776, 0, 13131, 0, 0, 0, 0, 13860, 0, 0, 7776, 0, 786, 0, 1215, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 801, 1215, 0, 0, 0, 0, 1224, 0, 792, 0, 0, 8046, 0, 1215, 0, 0, 0, 0, 13905, 8505, 0, 0, 0, 0, 7830, 0, 774, 0, 0, 0, 13905, 0, 1224, 0, 13905, 0, 0]
private theorem sf102 : (List.range 81).all (fun j => fast (81*102+j) (w102[j]?.getD 0) (z102[j]?.getD 0)) = true := by decide
private theorem s102 : shard 102 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf102) j hj)
private def w103 : Array Nat := #[0, 0, 13608, 0, 7209, 0, 13608, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 1233, 13608, 0, 0, 0, 0, 13617, 0, 1224, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 14337, 1296, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 14337, 0, 7938, 0, 14337, 0, 0, 13608, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7938, 0, 7947, 0, 7938, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 14346]
private def z103 : Array Nat := #[0, 0, 1215, 0, 7209, 0, 1215, 0, 0, 0, 7938, 0, 7209, 0, 0, 0, 0, 1233, 13608, 0, 0, 0, 0, 1224, 0, 900, 0, 0, 1134, 0, 1296, 0, 0, 0, 0, 7938, 8424, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 14337, 0, 7938, 0, 14013, 0, 0, 1215, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7830, 0, 7947, 0, 7938, 0, 0, 0, 7938, 0, 1224, 0, 0, 0, 0, 13887]
private theorem sf103 : (List.range 81).all (fun j => fast (81*103+j) (w103[j]?.getD 0) (z103[j]?.getD 0)) = true := by decide
private theorem s103 : shard 103 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf103) j hj)
private def w104 : Array Nat := #[0, 1215, 0, 13608, 0, 0, 0, 0, 14013, 13608, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 14013, 0, 7938, 0, 14013, 0, 0, 1215, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 7857, 0, 7866, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 13941, 0, 0, 1377, 0, 7236, 0, 13770, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 7992, 13770, 0, 0, 0, 0, 7992, 0, 7992, 0]
private def z104 : Array Nat := #[0, 1215, 0, 1215, 0, 0, 0, 0, 14013, 1215, 0, 0, 0, 0, 1233, 0, 7938, 0, 0, 0, 1224, 0, 819, 0, 819, 0, 0, 1215, 0, 0, 0, 0, 7857, 0, 7965, 0, 0, 0, 7938, 0, 7254, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 14022, 0, 0, 7938, 0, 7236, 0, 1377, 0, 0, 0, 7236, 0, 7182, 0, 0, 0, 0, 7992, 14499, 0, 0, 0, 0, 1386, 0, 1386, 0]
private theorem sf104 : (List.range 81).all (fun j => fast (81*104+j) (w104[j]?.getD 0) (z104[j]?.getD 0)) = true := by decide
private theorem s104 : shard 104 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf104) j hj)
private def w105 : Array Nat := #[0, 0, 1215, 0, 1218, 0, 13608, 0, 0, 0, 13617, 0, 13617, 0, 0, 0, 0, 1233, 13608, 0, 0, 0, 0, 13617, 0, 1224, 0, 0, 972, 0, 13365, 0, 0, 0, 0, 14337, 13365, 0, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 14337, 0, 7830, 0, 14337, 0, 0, 13365, 0, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 7803, 0, 7812, 0, 7803, 0, 0, 0, 7803, 0, 7830, 0, 0, 0, 0, 14346]
private def z105 : Array Nat := #[0, 0, 7776, 0, 7779, 0, 1215, 0, 0, 0, 1224, 0, 13617, 0, 0, 0, 0, 7794, 14337, 0, 0, 0, 0, 1224, 0, 1224, 0, 0, 972, 0, 972, 0, 0, 0, 0, 7830, 972, 0, 0, 0, 0, 14346, 0, 7830, 0, 0, 0, 981, 0, 1251, 0, 14337, 0, 0, 972, 0, 0, 0, 0, 7830, 0, 7803, 0, 0, 0, 7587, 0, 7092, 0, 7830, 0, 0, 0, 7830, 0, 981, 0, 0, 0, 0, 7821]
private theorem sf105 : (List.range 81).all (fun j => fast (81*105+j) (w105[j]?.getD 0) (z105[j]?.getD 0)) = true := by decide
private theorem s105 : shard 105 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf105) j hj)
private def w106 : Array Nat := #[0, 13365, 0, 13365, 0, 0, 0, 0, 14337, 13365, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 14337, 0, 7938, 0, 14337, 0, 0, 13365, 0, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 7695, 0, 7704, 0, 7695, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 14346, 0, 0, 7938, 0, 7236, 0, 1377, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 7992, 7938, 0, 0, 0, 0, 7992, 0, 7992, 0]
private def z106 : Array Nat := #[0, 972, 0, 1296, 0, 0, 0, 0, 14337, 13365, 0, 0, 0, 0, 14346, 0, 7938, 0, 0, 0, 14337, 0, 1305, 0, 14337, 0, 0, 972, 0, 0, 0, 0, 7695, 0, 7938, 0, 0, 0, 7695, 0, 7947, 0, 7695, 0, 0, 0, 7695, 0, 1305, 0, 0, 0, 0, 14022, 0, 0, 14364, 0, 7236, 0, 7938, 0, 0, 0, 7020, 0, 7020, 0, 0, 0, 0, 7992, 8667, 0, 0, 0, 0, 7947, 0, 7992, 0]
private theorem sf106 : (List.range 81).all (fun j => fast (81*106+j) (w106[j]?.getD 0) (z106[j]?.getD 0)) = true := by decide
private theorem s106 : shard 106 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf106) j hj)
private def w107 : Array Nat := #[13365, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 7857, 0, 7866, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 14346, 0, 0, 7857, 0, 7182, 0, 1296, 0, 0, 0, 7182, 0, 7182, 0, 0, 0, 0, 7992, 1296, 0, 0, 0, 0, 1305, 0, 7992, 0, 0, 8586, 0, 1296, 0, 0, 0, 0, 14499, 8586, 0, 0, 0, 0, 7911, 0, 7965, 0, 0, 0, 14499, 0, 7911, 0, 14499, 0, 0]
private def z107 : Array Nat := #[972, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 14346, 0, 7866, 0, 7857, 0, 0, 0, 7857, 0, 1224, 0, 0, 0, 0, 14022, 0, 0, 1134, 0, 7182, 0, 7857, 0, 0, 0, 7911, 0, 7182, 0, 0, 0, 0, 14508, 7857, 0, 0, 0, 0, 7866, 0, 1413, 0, 0, 1134, 0, 8586, 0, 0, 0, 0, 7911, 8424, 0, 0, 0, 0, 7911, 0, 7911, 0, 0, 0, 14391, 0, 7911, 0, 14499, 0, 0]
private theorem sf107 : (List.range 81).all (fun j => fast (81*107+j) (w107[j]?.getD 0) (z107[j]?.getD 0)) = true := by decide
private theorem s107 : shard 107 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf107) j hj)
private def w108 : Array Nat := #[0, 0, 15309, 0, 10938, 0, 15309, 0, 0, 0, 15318, 0, 15318, 0, 0, 0, 0, 10953, 15309, 0, 0, 0, 0, 15318, 0, 10944, 0, 0, 6615, 0, 2241, 0, 0, 0, 0, 13125, 6615, 0, 0, 0, 0, 6633, 0, 2259, 0, 0, 0, 13131, 0, 2250, 0, 4383, 0, 0, 13122, 0, 0, 0, 0, 15363, 0, 10989, 0, 0, 0, 15363, 0, 10998, 0, 15363, 0, 0, 0, 15363, 0, 15363, 0, 0, 0, 0, 10998]
private def z108 : Array Nat := #[0, 0, 10935, 0, 10938, 0, 10935, 0, 0, 0, 10944, 0, 2205, 0, 0, 0, 0, 10953, 15309, 0, 0, 0, 0, 10944, 0, 10938, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 2247, 2241, 0, 0, 0, 0, 2259, 0, 6618, 0, 0, 0, 10944, 0, 11010, 0, 4383, 0, 0, 13122, 0, 0, 0, 0, 10989, 0, 6591, 0, 0, 0, 10989, 0, 2232, 0, 10989, 0, 0, 0, 10989, 0, 4383, 0, 0, 0, 0, 11007]
private theorem sf108 : (List.range 81).all (fun j => fast (81*108+j) (w108[j]?.getD 0) (z108[j]?.getD 0)) = true := by decide
private theorem s108 : shard 108 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf108) j hj)
private def w109 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 13125, 6723, 0, 0, 0, 0, 6741, 0, 6741, 0, 0, 0, 13131, 0, 6732, 0, 4383, 0, 0, 13203, 0, 0, 0, 0, 15471, 0, 11097, 0, 0, 0, 11097, 0, 8964, 0, 15471, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 0, 17505, 0, 0, 11097, 0, 8937, 0, 15471, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 11115, 15471, 0, 0, 0, 0, 15480, 0, 11106, 0]
private def z109 : Array Nat := #[0, 6723, 0, 2349, 0, 0, 0, 0, 13125, 8910, 0, 0, 0, 0, 6741, 0, 11115, 0, 0, 0, 4383, 0, 2358, 0, 4383, 0, 0, 11097, 0, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 15363, 0, 8964, 0, 11097, 0, 0, 0, 11097, 0, 15471, 0, 0, 0, 0, 11106, 0, 0, 15336, 0, 8937, 0, 11097, 0, 0, 0, 8937, 0, 8964, 0, 0, 0, 0, 10980, 15336, 0, 0, 0, 0, 11106, 0, 11106, 0]
private theorem sf109 : (List.range 81).all (fun j => fast (81*109+j) (w109[j]?.getD 0) (z109[j]?.getD 0)) = true := by decide
private theorem s109 : shard 109 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf109) j hj)
private def w110 : Array Nat := #[13122, 0, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 15471, 0, 15480, 0, 15471, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 0, 15480, 0, 0, 11016, 0, 8883, 0, 11016, 0, 0, 0, 8883, 0, 8883, 0, 0, 0, 0, 11034, 15390, 0, 0, 0, 0, 11025, 0, 11025, 0, 0, 6750, 0, 2376, 0, 0, 0, 0, 15525, 2376, 0, 0, 0, 0, 15534, 0, 11160, 0, 0, 0, 15525, 0, 2385, 0, 15525, 0, 0]
private def z110 : Array Nat := #[4374, 0, 0, 0, 0, 15471, 0, 11097, 0, 0, 0, 15480, 0, 11100, 0, 15471, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 0, 11106, 0, 0, 11097, 0, 11100, 0, 11016, 0, 0, 0, 8883, 0, 8883, 0, 0, 0, 0, 11115, 11016, 0, 0, 0, 0, 11025, 0, 11133, 0, 0, 2376, 0, 15498, 0, 0, 0, 0, 11151, 15498, 0, 0, 0, 0, 2394, 0, 2394, 0, 0, 0, 15525, 0, 2385, 0, 4545, 0, 0]
private theorem sf110 : (List.range 81).all (fun j => fast (81*110+j) (w110[j]?.getD 0) (z110[j]?.getD 0)) = true := by decide
private theorem s110 : shard 110 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf110) j hj)
private def w111 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 13125, 7047, 0, 0, 0, 0, 7065, 0, 11439, 0, 0, 0, 13131, 0, 2682, 0, 13131, 0, 0, 13365, 0, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 11421, 0, 9288, 0, 11421, 0, 0, 0, 11421, 0, 15795, 0, 0, 0, 0, 17505, 0, 0, 11421, 0, 9261, 0, 11421, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 11430, 0]
private def z111 : Array Nat := #[0, 11421, 0, 2673, 0, 0, 0, 0, 7053, 7047, 0, 0, 0, 0, 11439, 0, 7050, 0, 0, 0, 13131, 0, 10947, 0, 4383, 0, 0, 4617, 0, 0, 0, 0, 11421, 0, 10989, 0, 0, 0, 9288, 0, 10992, 0, 11421, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 10998, 0, 0, 10989, 0, 10965, 0, 11421, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10980, 11421, 0, 0, 0, 0, 11430, 0, 10971, 0]
private theorem sf111 : (List.range 81).all (fun j => fast (81*111+j) (w111[j]?.getD 0) (z111[j]?.getD 0)) = true := by decide
private theorem s111 : shard 111 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf111) j hj)
private def w112 : Array Nat := #[13365, 0, 0, 0, 0, 15795, 0, 11421, 0, 0, 0, 15795, 0, 9396, 0, 15795, 0, 0, 0, 15795, 0, 15795, 0, 0, 0, 0, 17505, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 11106, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11475, 7209, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 15849, 0, 9450, 0, 11475, 0, 0]
private def z112 : Array Nat := #[11421, 0, 0, 0, 0, 11421, 0, 11097, 0, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 0, 11421, 0, 15471, 0, 0, 0, 0, 17505, 0, 0, 11421, 0, 9423, 0, 11097, 0, 0, 0, 8964, 0, 9396, 0, 0, 0, 0, 11358, 11421, 0, 0, 0, 0, 11106, 0, 11106, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11151, 7209, 0, 0, 0, 0, 9450, 0, 11160, 0, 0, 0, 11475, 0, 11592, 0, 15525, 0, 0]
private theorem sf112 : (List.range 81).all (fun j => fast (81*112+j) (w112[j]?.getD 0) (z112[j]?.getD 0)) = true := by decide
private theorem s112 : shard 112 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf112) j hj)
private def w113 : Array Nat := #[0, 0, 11421, 0, 9315, 0, 11421, 0, 0, 0, 9315, 0, 9315, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 11025, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 15957, 0, 9450, 0, 15957, 0, 0, 13608, 0, 0, 0, 0, 15957, 0, 11583, 0, 0, 0, 11583, 0, 9423, 0, 15957, 0, 0, 0, 15957, 0, 15957, 0, 0, 0, 0, 17667]
private def z113 : Array Nat := #[0, 0, 11421, 0, 11100, 0, 11016, 0, 0, 0, 9396, 0, 9315, 0, 0, 0, 0, 11115, 11421, 0, 0, 0, 0, 11025, 0, 11025, 0, 0, 7236, 0, 11502, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 9450, 0, 11628, 0, 0, 0, 11583, 0, 2871, 0, 11583, 0, 0, 7128, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 9423, 0, 9423, 0, 11583, 0, 0, 0, 11583, 0, 15957, 0, 0, 0, 0, 11592]
private theorem sf113 : (List.range 81).all (fun j => fast (81*113+j) (w113[j]?.getD 0) (z113[j]?.getD 0)) = true := by decide
private theorem s113 : shard 113 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf113) j hj)
private def w114 : Array Nat := #[13122, 0, 0, 0, 0, 15795, 0, 11421, 0, 0, 0, 11421, 0, 15804, 0, 15795, 0, 0, 0, 15795, 0, 15795, 0, 0, 0, 0, 11430, 0, 0, 11178, 0, 9288, 0, 11178, 0, 0, 0, 9045, 0, 9045, 0, 0, 0, 0, 11196, 15552, 0, 0, 0, 0, 11187, 0, 11430, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 11475, 7074, 0, 0, 0, 0, 15858, 0, 11484, 0, 0, 0, 15849, 0, 7083, 0, 15849, 0, 0]
private def z114 : Array Nat := #[13122, 0, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 11430, 0, 11430, 0, 11421, 0, 0, 0, 11421, 0, 15795, 0, 0, 0, 0, 11430, 0, 0, 11178, 0, 10992, 0, 11421, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 11007, 11178, 0, 0, 0, 0, 11430, 0, 11457, 0, 0, 7074, 0, 2700, 0, 0, 0, 0, 11475, 9261, 0, 0, 0, 0, 11484, 0, 11466, 0, 0, 0, 11475, 0, 2709, 0, 11475, 0, 0]
private theorem sf114 : (List.range 81).all (fun j => fast (81*114+j) (w114[j]?.getD 0) (z114[j]?.getD 0)) = true := by decide
private theorem s114 : shard 114 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf114) j hj)
private def w115 : Array Nat := #[0, 0, 15552, 0, 9153, 0, 11178, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 11196, 15552, 0, 0, 0, 0, 11187, 0, 11430, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 11583, 6966, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 11583, 0, 9450, 0, 15957, 0, 0, 13365, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 15822, 0, 9423, 0, 11583, 0, 0, 0, 11583, 0, 15957, 0, 0, 0, 0, 17991]
private def z115 : Array Nat := #[0, 0, 11178, 0, 9396, 0, 11421, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 11106, 0, 0, 11340, 0, 2592, 0, 0, 0, 0, 11475, 6966, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 15849, 0, 9450, 0, 11583, 0, 0, 4617, 0, 0, 0, 0, 15822, 0, 11448, 0, 0, 0, 11232, 0, 9423, 0, 15822, 0, 0, 0, 15822, 0, 15822, 0, 0, 0, 0, 11457]
private theorem sf115 : (List.range 81).all (fun j => fast (81*115+j) (w115[j]?.getD 0) (z115[j]?.getD 0)) = true := by decide
private theorem s115 : shard 115 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf115) j hj)
private def w116 : Array Nat := #[0, 7128, 0, 7128, 0, 0, 0, 0, 15957, 7128, 0, 0, 0, 0, 15966, 0, 15966, 0, 0, 0, 15957, 0, 7137, 0, 15957, 0, 0, 4617, 0, 0, 0, 0, 11502, 0, 11502, 0, 0, 0, 15714, 0, 9369, 0, 11502, 0, 0, 0, 11502, 0, 15876, 0, 0, 0, 0, 11511, 0, 0, 15714, 0, 9342, 0, 11502, 0, 0, 0, 9342, 0, 9342, 0, 0, 0, 0, 11358, 11502, 0, 0, 0, 0, 11511, 0, 11511, 0]
private def z116 : Array Nat := #[0, 7128, 0, 7128, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 15966, 0, 11592, 0, 0, 0, 11430, 0, 11511, 0, 15957, 0, 0, 4617, 0, 0, 0, 0, 11340, 0, 11610, 0, 0, 0, 11340, 0, 9369, 0, 11340, 0, 0, 0, 11340, 0, 11502, 0, 0, 0, 0, 17667, 0, 0, 11340, 0, 9342, 0, 11340, 0, 0, 0, 9180, 0, 9342, 0, 0, 0, 0, 11358, 15714, 0, 0, 0, 0, 11349, 0, 11592, 0]
private theorem sf116 : (List.range 81).all (fun j => fast (81*116+j) (w116[j]?.getD 0) (z116[j]?.getD 0)) = true := by decide
private theorem s116 : shard 116 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf116) j hj)
private def w117 : Array Nat := #[0, 10935, 0, 15309, 0, 0, 0, 0, 10938, 15309, 0, 0, 0, 0, 10953, 0, 10953, 0, 0, 0, 10944, 0, 10944, 0, 10944, 0, 0, 10935, 0, 0, 0, 0, 16092, 0, 16092, 0, 0, 0, 16092, 0, 16101, 0, 16092, 0, 0, 0, 16092, 0, 16092, 0, 0, 0, 0, 18234, 0, 0, 10989, 0, 10992, 0, 10989, 0, 0, 0, 10998, 0, 10998, 0, 0, 0, 0, 11007, 15363, 0, 0, 0, 0, 10998, 0, 5166, 0]
private def z117 : Array Nat := #[0, 10935, 0, 10935, 0, 0, 0, 0, 8022, 10935, 0, 0, 0, 0, 10953, 0, 8022, 0, 0, 0, 10944, 0, 5112, 0, 5112, 0, 0, 10935, 0, 0, 0, 0, 16092, 0, 11718, 0, 0, 0, 10260, 0, 2988, 0, 16092, 0, 0, 0, 16092, 0, 16092, 0, 0, 0, 0, 11736, 0, 0, 10989, 0, 11721, 0, 5157, 0, 0, 0, 5166, 0, 18288, 0, 0, 0, 0, 11736, 10989, 0, 0, 0, 0, 5166, 0, 5166, 0]
private theorem sf117 : (List.range 81).all (fun j => fast (81*117+j) (w117[j]?.getD 0) (z117[j]?.getD 0)) = true := by decide
private theorem s117 : shard 117 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf117) j hj)
private def w118 : Array Nat := #[15309, 0, 0, 0, 0, 16200, 0, 16200, 0, 0, 0, 10368, 0, 16209, 0, 16200, 0, 0, 0, 16200, 0, 16200, 0, 0, 0, 0, 18234, 0, 0, 11097, 0, 8964, 0, 11097, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 11115, 15471, 0, 0, 0, 0, 11106, 0, 11106, 0, 0, 11097, 0, 15471, 0, 0, 0, 0, 18279, 11097, 0, 0, 0, 0, 16254, 0, 16254, 0, 0, 0, 18279, 0, 16254, 0, 18279, 0, 0]
private def z118 : Array Nat := #[10935, 0, 0, 0, 0, 10368, 0, 11826, 0, 0, 0, 10368, 0, 16209, 0, 10368, 0, 0, 0, 10368, 0, 16200, 0, 0, 0, 0, 18234, 0, 0, 8181, 0, 3132, 0, 11097, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 12573, 11097, 0, 0, 0, 0, 11106, 0, 11835, 0, 0, 8181, 0, 11097, 0, 0, 0, 0, 18279, 15336, 0, 0, 0, 0, 10422, 0, 11880, 0, 0, 0, 18279, 0, 16254, 0, 18279, 0, 0]
private theorem sf118 : (List.range 81).all (fun j => fast (81*118+j) (w118[j]?.getD 0) (z118[j]?.getD 0)) = true := by decide
private theorem s118 : shard 118 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf118) j hj)
private def w119 : Array Nat := #[0, 0, 15471, 0, 11100, 0, 15471, 0, 0, 0, 15480, 0, 15480, 0, 0, 0, 0, 11115, 15471, 0, 0, 0, 0, 15480, 0, 11106, 0, 0, 11016, 0, 11016, 0, 0, 0, 0, 18387, 11016, 0, 0, 0, 0, 16254, 0, 16254, 0, 0, 0, 18387, 0, 16254, 0, 18387, 0, 0, 11016, 0, 0, 0, 0, 16227, 0, 16227, 0, 0, 0, 16227, 0, 16236, 0, 16227, 0, 0, 0, 16227, 0, 16227, 0, 0, 0, 0, 18396]
private def z119 : Array Nat := #[0, 0, 11097, 0, 11100, 0, 11097, 0, 0, 0, 11106, 0, 16209, 0, 0, 0, 0, 11115, 15471, 0, 0, 0, 0, 11106, 0, 5274, 0, 0, 11124, 0, 11016, 0, 0, 0, 0, 12555, 8100, 0, 0, 0, 0, 16254, 0, 16254, 0, 0, 0, 16929, 0, 16254, 0, 18387, 0, 0, 8100, 0, 0, 0, 0, 16227, 0, 16227, 0, 0, 0, 10341, 0, 16236, 0, 16227, 0, 0, 0, 16227, 0, 16173, 0, 0, 0, 0, 12564]
private theorem sf119 : (List.range 81).all (fun j => fast (81*119+j) (w119[j]?.getD 0) (z119[j]?.getD 0)) = true := by decide
private theorem s119 : shard 119 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf119) j hj)
private def w120 : Array Nat := #[15309, 0, 0, 0, 0, 16524, 0, 12150, 0, 0, 0, 12150, 0, 16533, 0, 16524, 0, 0, 0, 16524, 0, 16524, 0, 0, 0, 0, 18234, 0, 0, 11421, 0, 7830, 0, 11421, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 12168, 11421, 0, 0, 0, 0, 11430, 0, 5598, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 18279, 11421, 0, 0, 0, 0, 16578, 0, 12204, 0, 0, 0, 18279, 0, 16578, 0, 18279, 0, 0]
private def z120 : Array Nat := #[10935, 0, 0, 0, 0, 12150, 0, 12150, 0, 0, 0, 10692, 0, 12159, 0, 12150, 0, 0, 0, 12150, 0, 16524, 0, 0, 0, 0, 12402, 0, 0, 12879, 0, 3456, 0, 12150, 0, 0, 0, 7830, 0, 3456, 0, 0, 0, 0, 11007, 11421, 0, 0, 0, 0, 12159, 0, 5166, 0, 0, 10962, 0, 11421, 0, 0, 0, 0, 12447, 8505, 0, 0, 0, 0, 12204, 0, 12204, 0, 0, 0, 16821, 0, 12204, 0, 18279, 0, 0]
private theorem sf120 : (List.range 81).all (fun j => fast (81*120+j) (w120[j]?.getD 0) (z120[j]?.getD 0)) = true := by decide
private theorem s120 : shard 120 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf120) j hj)
private def w121 : Array Nat := #[0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 5598, 0, 0, 11340, 0, 11502, 0, 0, 0, 0, 18711, 11502, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 18711, 0, 16686, 0, 18711, 0, 0, 11421, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 10854, 0, 10152, 0, 12312, 0, 0, 0, 12312, 0, 16686, 0, 0, 0, 0, 18720]
private def z121 : Array Nat := #[0, 0, 11421, 0, 7938, 0, 5589, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 12168, 11421, 0, 0, 0, 0, 5598, 0, 5598, 0, 0, 11340, 0, 11340, 0, 0, 0, 0, 12555, 11340, 0, 0, 0, 0, 10854, 0, 12204, 0, 0, 0, 12879, 0, 12312, 0, 18711, 0, 0, 11421, 0, 0, 0, 0, 10854, 0, 12177, 0, 0, 0, 10719, 0, 10152, 0, 10854, 0, 0, 0, 10854, 0, 10854, 0, 0, 0, 0, 12564]
private theorem sf121 : (List.range 81).all (fun j => fast (81*121+j) (w121[j]?.getD 0) (z121[j]?.getD 0)) = true := by decide
private theorem s121 : shard 121 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf121) j hj)
private def w122 : Array Nat := #[0, 11421, 0, 11421, 0, 0, 0, 0, 18387, 11421, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 0, 16929, 0, 16686, 0, 18387, 0, 0, 11421, 0, 0, 0, 0, 12231, 0, 12231, 0, 0, 0, 10773, 0, 10098, 0, 12231, 0, 0, 0, 12231, 0, 16605, 0, 0, 0, 0, 12483, 0, 0, 11583, 0, 9423, 0, 11583, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 16740, 15957, 0, 0, 0, 0, 16740, 0, 16740, 0]
private def z122 : Array Nat := #[0, 8100, 0, 5589, 0, 0, 0, 0, 16929, 11421, 0, 0, 0, 0, 10854, 0, 12312, 0, 0, 0, 16929, 0, 16686, 0, 16929, 0, 0, 8100, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 10854, 0, 10098, 0, 12312, 0, 0, 0, 12312, 0, 12231, 0, 0, 0, 0, 12483, 0, 0, 8667, 0, 3591, 0, 11583, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 12366, 11583, 0, 0, 0, 0, 16740, 0, 12366, 0]
private theorem sf122 : (List.range 81).all (fun j => fast (81*122+j) (w122[j]?.getD 0) (z122[j]?.getD 0)) = true := by decide
private theorem s122 : shard 122 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf122) j hj)
private def w123 : Array Nat := #[0, 0, 11421, 0, 11424, 0, 11421, 0, 0, 0, 11430, 0, 15804, 0, 0, 0, 0, 11439, 15795, 0, 0, 0, 0, 11430, 0, 11430, 0, 0, 11178, 0, 11178, 0, 0, 0, 0, 12879, 11178, 0, 0, 0, 0, 16578, 0, 16578, 0, 0, 0, 17253, 0, 16578, 0, 18711, 0, 0, 11178, 0, 0, 0, 0, 16551, 0, 16551, 0, 0, 0, 10719, 0, 16560, 0, 16551, 0, 0, 0, 16551, 0, 16551, 0, 0, 0, 0, 12888]
private def z123 : Array Nat := #[0, 0, 8505, 0, 12882, 0, 11421, 0, 0, 0, 11430, 0, 11430, 0, 0, 0, 0, 12897, 11421, 0, 0, 0, 0, 11430, 0, 12159, 0, 0, 8532, 0, 5346, 0, 0, 0, 0, 12879, 11178, 0, 0, 0, 0, 10746, 0, 12204, 0, 0, 0, 12879, 0, 16578, 0, 12879, 0, 0, 11178, 0, 0, 0, 0, 10719, 0, 12177, 0, 0, 0, 10719, 0, 16560, 0, 10719, 0, 0, 0, 10719, 0, 16551, 0, 0, 0, 0, 12888]
private theorem sf123 : (List.range 81).all (fun j => fast (81*123+j) (w123[j]?.getD 0) (z123[j]?.getD 0)) = true := by decide
private theorem s123 : shard 123 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf123) j hj)
private def w124 : Array Nat := #[0, 11178, 0, 11178, 0, 0, 0, 0, 18711, 15552, 0, 0, 0, 0, 10854, 0, 12312, 0, 0, 0, 18711, 0, 16686, 0, 18711, 0, 0, 11178, 0, 0, 0, 0, 16443, 0, 12069, 0, 0, 0, 12069, 0, 9936, 0, 16443, 0, 0, 0, 16443, 0, 16443, 0, 0, 0, 0, 18477, 0, 0, 8667, 0, 9423, 0, 11583, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 12366, 11583, 0, 0, 0, 0, 16740, 0, 16740, 0]
private def z124 : Array Nat := #[0, 5346, 0, 11502, 0, 0, 0, 0, 12879, 11178, 0, 0, 0, 0, 10854, 0, 10854, 0, 0, 0, 17253, 0, 10854, 0, 18711, 0, 0, 5346, 0, 0, 0, 0, 12069, 0, 12069, 0, 0, 0, 10611, 0, 9936, 0, 12069, 0, 0, 0, 12069, 0, 16443, 0, 0, 0, 0, 12564, 0, 0, 8667, 0, 9423, 0, 8667, 0, 0, 0, 10881, 0, 9423, 0, 0, 0, 0, 10908, 10854, 0, 0, 0, 0, 10908, 0, 12366, 0]
private theorem sf124 : (List.range 81).all (fun j => fast (81*124+j) (w124[j]?.getD 0) (z124[j]?.getD 0)) = true := by decide
private theorem s124 : shard 124 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf124) j hj)
private def w125 : Array Nat := #[11178, 0, 0, 0, 0, 12231, 0, 12231, 0, 0, 0, 10773, 0, 16614, 0, 12231, 0, 0, 0, 12231, 0, 16605, 0, 0, 0, 0, 18720, 0, 0, 8586, 0, 9369, 0, 11502, 0, 0, 0, 9369, 0, 9369, 0, 0, 0, 0, 16740, 11502, 0, 0, 0, 0, 16740, 0, 16740, 0, 0, 8586, 0, 11502, 0, 0, 0, 0, 17415, 8586, 0, 0, 0, 0, 16713, 0, 16713, 0, 0, 0, 17415, 0, 16713, 0, 18873, 0, 0]
private def z125 : Array Nat := #[5346, 0, 0, 0, 0, 10773, 0, 12069, 0, 0, 0, 10611, 0, 12240, 0, 10773, 0, 0, 0, 10773, 0, 10773, 0, 0, 0, 0, 18396, 0, 0, 8586, 0, 7911, 0, 12960, 0, 0, 0, 7911, 0, 9369, 0, 0, 0, 0, 10908, 8586, 0, 0, 0, 0, 16740, 0, 16740, 0, 0, 8586, 0, 8586, 0, 0, 0, 0, 13041, 8586, 0, 0, 0, 0, 10827, 0, 10881, 0, 0, 0, 12933, 0, 16713, 0, 17415, 0, 0]
private theorem sf125 : (List.range 81).all (fun j => fast (81*125+j) (w125[j]?.getD 0) (z125[j]?.getD 0)) = true := by decide
private theorem s125 : shard 125 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf125) j hj)
private def w126 : Array Nat := #[13122, 0, 0, 0, 0, 13128, 0, 13125, 0, 0, 0, 13140, 0, 10956, 0, 13140, 0, 0, 0, 13131, 0, 13131, 0, 0, 0, 0, 750, 0, 0, 13851, 0, 15363, 0, 17496, 0, 0, 0, 15363, 0, 15363, 0, 0, 0, 0, 13869, 17496, 0, 0, 0, 0, 17505, 0, 5112, 0, 0, 15336, 0, 15336, 0, 0, 0, 0, 16092, 15336, 0, 0, 0, 0, 16101, 0, 11727, 0, 0, 0, 16092, 0, 15345, 0, 16092, 0, 0]
private def z126 : Array Nat := #[13122, 0, 0, 0, 0, 13857, 0, 732, 0, 0, 0, 747, 0, 750, 0, 10953, 0, 0, 0, 10944, 0, 4383, 0, 0, 0, 0, 7311, 0, 0, 13851, 0, 10989, 0, 5103, 0, 0, 0, 10989, 0, 15363, 0, 0, 0, 0, 11007, 13851, 0, 0, 0, 0, 5112, 0, 5112, 0, 0, 10962, 0, 15336, 0, 0, 0, 0, 11718, 10233, 0, 0, 0, 0, 10980, 0, 10980, 0, 0, 0, 16092, 0, 10971, 0, 5112, 0, 0]
private theorem sf126 : (List.range 81).all (fun j => fast (81*126+j) (w126[j]?.getD 0) (z126[j]?.getD 0)) = true := by decide
private theorem s126 : shard 126 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf126) j hj)
private def w127 : Array Nat := #[0, 0, 17496, 0, 15471, 0, 17496, 0, 0, 0, 11097, 0, 15471, 0, 0, 0, 0, 17514, 17496, 0, 0, 0, 0, 17505, 0, 17505, 0, 0, 11097, 0, 15471, 0, 0, 0, 0, 16200, 11097, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 0, 16200, 0, 9693, 0, 16200, 0, 0, 13284, 0, 0, 0, 0, 15525, 0, 11151, 0, 0, 0, 11151, 0, 15534, 0, 15525, 0, 0, 0, 15525, 0, 15525, 0, 0, 0, 0, 17559]
private def z127 : Array Nat := #[0, 0, 13851, 0, 11097, 0, 17496, 0, 0, 0, 10368, 0, 10368, 0, 0, 0, 0, 5121, 17496, 0, 0, 0, 0, 17505, 0, 5112, 0, 0, 7452, 0, 11097, 0, 0, 0, 0, 11826, 10368, 0, 0, 0, 0, 16209, 0, 9693, 0, 0, 0, 16092, 0, 11106, 0, 16200, 0, 0, 14013, 0, 0, 0, 0, 11151, 0, 11151, 0, 0, 0, 9693, 0, 11160, 0, 11151, 0, 0, 0, 11151, 0, 15525, 0, 0, 0, 0, 5166]
private theorem sf127 : (List.range 81).all (fun j => fast (81*127+j) (w127[j]?.getD 0) (z127[j]?.getD 0)) = true := by decide
private theorem s127 : shard 127 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf127) j hj)
private def w128 : Array Nat := #[0, 11016, 0, 15390, 0, 0, 0, 0, 16200, 11016, 0, 0, 0, 0, 16209, 0, 16209, 0, 0, 0, 16200, 0, 11025, 0, 16200, 0, 0, 13203, 0, 0, 0, 0, 15525, 0, 15525, 0, 0, 0, 15525, 0, 15534, 0, 15525, 0, 0, 0, 15525, 0, 15525, 0, 0, 0, 0, 17667, 0, 0, 14013, 0, 15498, 0, 17658, 0, 0, 0, 15498, 0, 15498, 0, 0, 0, 0, 16254, 17658, 0, 0, 0, 0, 16254, 0, 16254, 0]
private def z128 : Array Nat := #[0, 7371, 0, 11016, 0, 0, 0, 0, 16200, 10287, 0, 0, 0, 0, 16209, 0, 11115, 0, 0, 0, 16200, 0, 11025, 0, 16200, 0, 0, 810, 0, 0, 0, 0, 15525, 0, 11151, 0, 0, 0, 16254, 0, 11088, 0, 15525, 0, 0, 0, 15525, 0, 15525, 0, 0, 0, 0, 5274, 0, 0, 14013, 0, 15498, 0, 14013, 0, 0, 0, 10395, 0, 15498, 0, 0, 0, 0, 16254, 16929, 0, 0, 0, 0, 16254, 0, 5274, 0]
private theorem sf128 : (List.range 81).all (fun j => fast (81*128+j) (w128[j]?.getD 0) (z128[j]?.getD 0)) = true := by decide
private theorem s128 : shard 128 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf128) j hj)
private def w129 : Array Nat := #[0, 0, 13851, 0, 11421, 0, 17496, 0, 0, 0, 11421, 0, 15795, 0, 0, 0, 0, 13869, 17496, 0, 0, 0, 0, 17505, 0, 17505, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 12150, 11421, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 0, 16524, 0, 10017, 0, 16524, 0, 0, 13608, 0, 0, 0, 0, 11475, 0, 11475, 0, 0, 0, 11475, 0, 11484, 0, 11475, 0, 0, 0, 11475, 0, 15849, 0, 0, 0, 0, 17559]
private def z129 : Array Nat := #[0, 0, 13851, 0, 11421, 0, 13851, 0, 0, 0, 7776, 0, 11421, 0, 0, 0, 0, 13869, 16767, 0, 0, 0, 0, 13860, 0, 5112, 0, 0, 7803, 0, 11421, 0, 0, 0, 0, 12150, 7776, 0, 0, 0, 0, 10017, 0, 11007, 0, 0, 0, 12150, 0, 11457, 0, 12150, 0, 0, 1215, 0, 0, 0, 0, 11475, 0, 7779, 0, 0, 0, 7830, 0, 11466, 0, 11475, 0, 0, 0, 11475, 0, 11475, 0, 0, 0, 0, 5166]
private theorem sf129 : (List.range 81).all (fun j => fast (81*129+j) (w129[j]?.getD 0) (z129[j]?.getD 0)) = true := by decide
private theorem s129 : shard 129 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf129) j hj)
private def w130 : Array Nat := #[0, 11421, 0, 15795, 0, 0, 0, 0, 16524, 15795, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 0, 16524, 0, 10125, 0, 16524, 0, 0, 11502, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 7938, 0, 9450, 0, 11583, 0, 0, 0, 11583, 0, 15957, 0, 0, 0, 0, 5598, 0, 0, 14337, 0, 11583, 0, 17982, 0, 0, 0, 7938, 0, 11583, 0, 0, 0, 0, 16578, 17982, 0, 0, 0, 0, 16578, 0, 12204, 0]
private def z130 : Array Nat := #[0, 11421, 0, 11421, 0, 0, 0, 0, 12150, 11421, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 0, 16524, 0, 10125, 0, 16200, 0, 0, 1296, 0, 0, 0, 0, 7938, 0, 12312, 0, 0, 0, 7938, 0, 9450, 0, 7938, 0, 0, 0, 7938, 0, 11583, 0, 0, 0, 0, 5598, 0, 0, 14337, 0, 7938, 0, 5589, 0, 0, 0, 7938, 0, 10854, 0, 0, 0, 0, 12204, 14337, 0, 0, 0, 0, 16254, 0, 16254, 0]
private theorem sf130 : (List.range 81).all (fun j => fast (81*130+j) (w130[j]?.getD 0) (z130[j]?.getD 0)) = true := by decide
private theorem s130 : shard 130 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf130) j hj)
private def w131 : Array Nat := #[13608, 0, 0, 0, 0, 15957, 0, 11583, 0, 0, 0, 11583, 0, 15966, 0, 15957, 0, 0, 0, 15957, 0, 15957, 0, 0, 0, 0, 17667, 0, 0, 14337, 0, 11502, 0, 5589, 0, 0, 0, 7857, 0, 11502, 0, 0, 0, 0, 16686, 17982, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 7857, 0, 11502, 0, 0, 0, 0, 16686, 7857, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 16686, 0, 10152, 0, 16686, 0, 0]
private def z131 : Array Nat := #[11421, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 10125, 0, 11592, 0, 11583, 0, 0, 0, 11583, 0, 15957, 0, 0, 0, 0, 14022, 0, 0, 7857, 0, 11610, 0, 5589, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 12312, 5589, 0, 0, 0, 0, 16686, 0, 12312, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 12312, 7857, 0, 0, 0, 0, 10098, 0, 10152, 0, 0, 0, 12204, 0, 11592, 0, 16686, 0, 0]
private theorem sf131 : (List.range 81).all (fun j => fast (81*131+j) (w131[j]?.getD 0) (z131[j]?.getD 0)) = true := by decide
private theorem s131 : shard 131 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf131) j hj)
private def w132 : Array Nat := #[0, 11178, 0, 15552, 0, 0, 0, 0, 16524, 15552, 0, 0, 0, 0, 16533, 0, 16533, 0, 0, 0, 16524, 0, 11187, 0, 16524, 0, 0, 13365, 0, 0, 0, 0, 15849, 0, 11475, 0, 0, 0, 11475, 0, 15858, 0, 15849, 0, 0, 0, 15849, 0, 15849, 0, 0, 0, 0, 14346, 0, 0, 14337, 0, 15822, 0, 14337, 0, 0, 0, 11448, 0, 15822, 0, 0, 0, 0, 16578, 14337, 0, 0, 0, 0, 16578, 0, 16578, 0]
private def z132 : Array Nat := #[0, 11178, 0, 11178, 0, 0, 0, 0, 12150, 11178, 0, 0, 0, 0, 16533, 0, 12159, 0, 0, 0, 13860, 0, 11430, 0, 16524, 0, 0, 11178, 0, 0, 0, 0, 11475, 0, 11475, 0, 0, 0, 10017, 0, 11484, 0, 11475, 0, 0, 0, 11475, 0, 15849, 0, 0, 0, 0, 12159, 0, 0, 10719, 0, 11448, 0, 14337, 0, 0, 0, 10719, 0, 10719, 0, 0, 0, 0, 12204, 14337, 0, 0, 0, 0, 16578, 0, 12204, 0]
private theorem sf132 : (List.range 81).all (fun j => fast (81*132+j) (w132[j]?.getD 0) (z132[j]?.getD 0)) = true := by decide
private theorem s132 : shard 132 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf132) j hj)
private def w133 : Array Nat := #[13365, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 7938, 0, 15966, 0, 11583, 0, 0, 0, 11583, 0, 15957, 0, 0, 0, 0, 17991, 0, 0, 17739, 0, 11340, 0, 17739, 0, 0, 0, 11340, 0, 15714, 0, 0, 0, 0, 12312, 17739, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 11340, 0, 15714, 0, 0, 0, 0, 12312, 11340, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 16551, 0, 10152, 0, 16686, 0, 0]
private def z133 : Array Nat := #[4617, 0, 0, 0, 0, 10125, 0, 7938, 0, 0, 0, 14346, 0, 11592, 0, 10125, 0, 0, 0, 10125, 0, 16686, 0, 0, 0, 0, 5598, 0, 0, 5346, 0, 11340, 0, 5346, 0, 0, 0, 7695, 0, 11340, 0, 0, 0, 0, 16578, 17739, 0, 0, 0, 0, 16578, 0, 12312, 0, 0, 7695, 0, 11340, 0, 0, 0, 0, 16551, 10611, 0, 0, 0, 0, 9936, 0, 10152, 0, 0, 0, 16551, 0, 10179, 0, 16551, 0, 0]
private theorem sf133 : (List.range 81).all (fun j => fast (81*133+j) (w133[j]?.getD 0) (z133[j]?.getD 0)) = true := by decide
private theorem s133 : shard 133 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf133) j hj)
private def w134 : Array Nat := #[0, 0, 14337, 0, 11502, 0, 17982, 0, 0, 0, 7857, 0, 11502, 0, 0, 0, 0, 16686, 17982, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 11259, 0, 11259, 0, 0, 0, 0, 12231, 11259, 0, 0, 0, 0, 10098, 0, 10098, 0, 0, 0, 12231, 0, 10098, 0, 16605, 0, 0, 1296, 0, 0, 0, 0, 15984, 0, 15984, 0, 0, 0, 10152, 0, 15993, 0, 15984, 0, 0, 0, 15984, 0, 15984, 0, 0, 0, 0, 16740]
private def z134 : Array Nat := #[0, 0, 14337, 0, 7857, 0, 5589, 0, 0, 0, 7857, 0, 10773, 0, 0, 0, 0, 16695, 14337, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 7857, 0, 11259, 0, 0, 0, 0, 12069, 7614, 0, 0, 0, 0, 10098, 0, 10098, 0, 0, 0, 16443, 0, 10098, 0, 12231, 0, 0, 7857, 0, 0, 0, 0, 16713, 0, 11610, 0, 0, 0, 10881, 0, 15993, 0, 16713, 0, 0, 0, 16713, 0, 15984, 0, 0, 0, 0, 16740]
private theorem sf134 : (List.range 81).all (fun j => fast (81*134+j) (w134[j]?.getD 0) (z134[j]?.getD 0)) = true := by decide
private theorem s134 : shard 134 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf134) j hj)
private def w135 : Array Nat := #[0, 13122, 0, 13122, 0, 0, 0, 0, 13125, 13122, 0, 0, 0, 0, 13140, 0, 2205, 0, 0, 0, 13131, 0, 2196, 0, 2196, 0, 0, 13122, 0, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 8802, 0, 8811, 0, 8802, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 8820, 0, 0, 13176, 0, 2244, 0, 2241, 0, 0, 0, 2250, 0, 2250, 0, 0, 0, 0, 2259, 13176, 0, 0, 0, 0, 2250, 0, 2250, 0]
private def z135 : Array Nat := #[0, 10935, 0, 2187, 0, 0, 0, 0, 10938, 13122, 0, 0, 0, 0, 10953, 0, 10938, 0, 0, 0, 10944, 0, 2196, 0, 2196, 0, 0, 10935, 0, 0, 0, 0, 8802, 0, 10938, 0, 0, 0, 8802, 0, 8805, 0, 8802, 0, 0, 0, 8802, 0, 2196, 0, 0, 0, 0, 8820, 0, 0, 8802, 0, 33, 0, 2241, 0, 0, 0, 2250, 0, 2250, 0, 0, 0, 0, 10992, 2241, 0, 0, 0, 0, 2250, 0, 8805, 0]
private theorem sf135 : (List.range 81).all (fun j => fast (81*135+j) (w135[j]?.getD 0) (z135[j]?.getD 0)) = true := by decide
private theorem s135 : shard 135 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf135) j hj)
private def w136 : Array Nat := #[13122, 0, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 8910, 0, 8919, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 15318, 0, 0, 13284, 0, 6777, 0, 13284, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 8928, 13284, 0, 0, 0, 0, 13293, 0, 2358, 0, 0, 13284, 0, 13284, 0, 0, 0, 0, 15363, 13284, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 15363, 0, 8964, 0, 15363, 0, 0]
private def z136 : Array Nat := #[2187, 0, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 15318, 0, 8919, 0, 8910, 0, 0, 0, 8910, 0, 2196, 0, 0, 0, 0, 17508, 0, 0, 11097, 0, 8964, 0, 8910, 0, 0, 0, 6777, 0, 2358, 0, 0, 0, 0, 11115, 13284, 0, 0, 0, 0, 8919, 0, 8982, 0, 0, 11097, 0, 13284, 0, 0, 0, 0, 8964, 13149, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 15363, 0, 8964, 0, 8964, 0, 0]
private theorem sf136 : (List.range 81).all (fun j => fast (81*136+j) (w136[j]?.getD 0) (z136[j]?.getD 0)) = true := by decide
private theorem s136 : shard 136 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf136) j hj)
private def w137 : Array Nat := #[0, 0, 13284, 0, 13287, 0, 13284, 0, 0, 0, 13293, 0, 13293, 0, 0, 0, 0, 13302, 13284, 0, 0, 0, 0, 13293, 0, 2358, 0, 0, 11016, 0, 13203, 0, 0, 0, 0, 15471, 13203, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 15471, 0, 8964, 0, 15471, 0, 0, 13203, 0, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 8937, 0, 8946, 0, 8937, 0, 0, 0, 8937, 0, 8883, 0, 0, 0, 0, 15480]
private def z137 : Array Nat := #[0, 0, 13284, 0, 8913, 0, 2349, 0, 0, 0, 2358, 0, 15480, 0, 0, 0, 0, 8928, 13284, 0, 0, 0, 0, 2358, 0, 2358, 0, 0, 11016, 0, 11016, 0, 0, 0, 0, 8964, 11016, 0, 0, 0, 0, 15480, 0, 8964, 0, 0, 0, 11025, 0, 2385, 0, 15471, 0, 0, 11016, 0, 0, 0, 0, 8883, 0, 8937, 0, 0, 0, 8964, 0, 8940, 0, 8883, 0, 0, 0, 8883, 0, 8883, 0, 0, 0, 0, 8955]
private theorem sf137 : (List.range 81).all (fun j => fast (81*137+j) (w137[j]?.getD 0) (z137[j]?.getD 0)) = true := by decide
private theorem s137 : shard 137 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf137) j hj)
private def w138 : Array Nat := #[13122, 0, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 9234, 0, 9243, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 15318, 0, 0, 9234, 0, 9288, 0, 2673, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 11439, 13608, 0, 0, 0, 0, 2682, 0, 2250, 0, 0, 11421, 0, 13608, 0, 0, 0, 0, 15363, 13608, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 15363, 0, 9288, 0, 15363, 0, 0]
private def z138 : Array Nat := #[13122, 0, 0, 0, 0, 9234, 0, 10938, 0, 0, 0, 10953, 0, 10956, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 11199, 0, 0, 11421, 0, 8805, 0, 2241, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 8820, 9234, 0, 0, 0, 0, 2250, 0, 2250, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 11235, 11421, 0, 0, 0, 0, 9288, 0, 10980, 0, 0, 0, 9288, 0, 2223, 0, 15363, 0, 0]
private theorem sf138 : (List.range 81).all (fun j => fast (81*138+j) (w138[j]?.getD 0) (z138[j]?.getD 0)) = true := by decide
private theorem s138 : shard 138 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf138) j hj)
private def w139 : Array Nat := #[0, 0, 13608, 0, 7209, 0, 2673, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 2691, 13608, 0, 0, 0, 0, 2682, 0, 2682, 0, 0, 11502, 0, 2754, 0, 0, 0, 0, 9396, 11502, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 15795, 0, 9396, 0, 15795, 0, 0, 13608, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 9261, 0, 9405, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 15345]
private def z139 : Array Nat := #[0, 0, 9234, 0, 9396, 0, 2673, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11115, 2673, 0, 0, 0, 0, 2682, 0, 8919, 0, 0, 11340, 0, 2592, 0, 0, 0, 0, 15363, 11502, 0, 0, 0, 0, 9288, 0, 8964, 0, 0, 0, 15363, 0, 9396, 0, 9396, 0, 0, 11421, 0, 0, 0, 0, 9261, 0, 8937, 0, 0, 0, 9261, 0, 9405, 0, 9261, 0, 0, 0, 9261, 0, 9396, 0, 0, 0, 0, 15345]
private theorem sf139 : (List.range 81).all (fun j => fast (81*139+j) (w139[j]?.getD 0) (z139[j]?.getD 0)) = true := by decide
private theorem s139 : shard 139 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf139) j hj)
private def w140 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 15471, 13608, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 15471, 0, 9396, 0, 15471, 0, 0, 2673, 0, 0, 0, 0, 9315, 0, 9396, 0, 0, 0, 9396, 0, 9324, 0, 9315, 0, 0, 0, 9315, 0, 9315, 0, 0, 0, 0, 15480, 0, 0, 13770, 0, 7236, 0, 13770, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 9450, 13770, 0, 0, 0, 0, 9450, 0, 9450, 0]
private def z140 : Array Nat := #[0, 11016, 0, 2673, 0, 0, 0, 0, 9396, 11421, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 15471, 0, 0, 11016, 0, 0, 0, 0, 9396, 0, 9423, 0, 0, 0, 9288, 0, 9432, 0, 9396, 0, 0, 0, 9396, 0, 9315, 0, 0, 0, 0, 15534, 0, 0, 11583, 0, 9423, 0, 9396, 0, 0, 0, 7236, 0, 9369, 0, 0, 0, 0, 9450, 13770, 0, 0, 0, 0, 9450, 0, 2385, 0]
private theorem sf140 : (List.range 81).all (fun j => fast (81*140+j) (w140[j]?.getD 0) (z140[j]?.getD 0)) = true := by decide
private theorem s140 : shard 140 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf140) j hj)
private def w141 : Array Nat := #[0, 0, 13608, 0, 9237, 0, 13608, 0, 0, 0, 13617, 0, 13617, 0, 0, 0, 0, 9252, 13608, 0, 0, 0, 0, 13617, 0, 2682, 0, 0, 2430, 0, 2430, 0, 0, 0, 0, 9288, 13365, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 15795, 0, 0, 13365, 0, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 9261, 0, 9270, 0, 9261, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 15372]
private def z141 : Array Nat := #[0, 0, 11421, 0, 11424, 0, 9234, 0, 0, 0, 9243, 0, 2682, 0, 0, 0, 0, 11439, 13608, 0, 0, 0, 0, 9243, 0, 11424, 0, 0, 11448, 0, 2430, 0, 0, 0, 0, 9288, 11178, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 9288, 0, 0, 11178, 0, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 9045, 0, 9270, 0, 9261, 0, 0, 0, 9261, 0, 9288, 0, 0, 0, 0, 17562]
private theorem sf141 : (List.range 81).all (fun j => fast (81*141+j) (w141[j]?.getD 0) (z141[j]?.getD 0)) = true := by decide
private theorem s141 : shard 141 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf141) j hj)
private def w142 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 15795, 13365, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 15795, 0, 9396, 0, 15795, 0, 0, 2430, 0, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 9153, 0, 9162, 0, 9153, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 15480, 0, 0, 11583, 0, 7236, 0, 13770, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 9450, 13770, 0, 0, 0, 0, 9450, 0, 9450, 0]
private def z142 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 17499, 2430, 0, 0, 0, 0, 15804, 0, 9405, 0, 0, 0, 17505, 0, 9396, 0, 15795, 0, 0, 2430, 0, 0, 0, 0, 9153, 0, 8964, 0, 0, 0, 9045, 0, 9405, 0, 9153, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 9306, 0, 0, 13635, 0, 7236, 0, 11583, 0, 0, 0, 7236, 0, 9207, 0, 0, 0, 0, 9279, 13635, 0, 0, 0, 0, 9450, 0, 9450, 0]
private theorem sf142 : (List.range 81).all (fun j => fast (81*142+j) (w142[j]?.getD 0) (z142[j]?.getD 0)) = true := by decide
private theorem s142 : shard 142 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf142) j hj)
private def w143 : Array Nat := #[2430, 0, 0, 0, 0, 9315, 0, 9315, 0, 0, 0, 9153, 0, 9324, 0, 9315, 0, 0, 0, 9315, 0, 9315, 0, 0, 0, 0, 15480, 0, 0, 11502, 0, 7182, 0, 9315, 0, 0, 0, 7182, 0, 7182, 0, 0, 0, 0, 9450, 13689, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 11502, 0, 13689, 0, 0, 0, 0, 9423, 11502, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 15957, 0, 0]
private def z143 : Array Nat := #[2430, 0, 0, 0, 0, 9153, 0, 9396, 0, 0, 0, 9153, 0, 9324, 0, 9153, 0, 0, 0, 9153, 0, 9315, 0, 0, 0, 0, 15480, 0, 0, 9153, 0, 9369, 0, 11502, 0, 0, 0, 7182, 0, 7182, 0, 0, 0, 0, 9450, 11502, 0, 0, 0, 0, 11511, 0, 9450, 0, 0, 11340, 0, 11502, 0, 0, 0, 0, 9423, 13527, 0, 0, 0, 0, 9207, 0, 9423, 0, 0, 0, 15525, 0, 9369, 0, 9369, 0, 0]
private theorem sf143 : (List.range 81).all (fun j => fast (81*143+j) (w143[j]?.getD 0) (z143[j]?.getD 0)) = true := by decide
private theorem s143 : shard 143 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf143) j hj)
private def w144 : Array Nat := #[13122, 0, 0, 0, 0, 13128, 0, 8751, 0, 0, 0, 8766, 0, 10956, 0, 2205, 0, 0, 0, 2196, 0, 2196, 0, 0, 0, 0, 10956, 0, 0, 18225, 0, 8802, 0, 18225, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 18243, 15309, 0, 0, 0, 0, 18234, 0, 18234, 0, 0, 8775, 0, 8775, 0, 0, 0, 0, 16092, 8775, 0, 0, 0, 0, 16101, 0, 16101, 0, 0, 0, 16092, 0, 8784, 0, 16092, 0, 0]
private def z144 : Array Nat := #[8748, 0, 0, 0, 0, 10941, 0, 10938, 0, 0, 0, 10953, 0, 11685, 0, 5121, 0, 0, 0, 5112, 0, 2196, 0, 0, 0, 0, 8040, 0, 0, 12393, 0, 2970, 0, 18225, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 11736, 18225, 0, 0, 0, 0, 18234, 0, 2979, 0, 0, 8775, 0, 8775, 0, 0, 0, 0, 12396, 8775, 0, 0, 0, 0, 16101, 0, 11709, 0, 0, 0, 10260, 0, 2952, 0, 16092, 0, 0]
private theorem sf144 : (List.range 81).all (fun j => fast (81*144+j) (w144[j]?.getD 0) (z144[j]?.getD 0)) = true := by decide
private theorem s144 : shard 144 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf144) j hj)
private def w145 : Array Nat := #[0, 0, 15309, 0, 8910, 0, 15309, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 18243, 15309, 0, 0, 0, 0, 15318, 0, 18234, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 10368, 8910, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 0, 10368, 0, 9693, 0, 16200, 0, 0, 13284, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 8964, 0, 8973, 0, 8964, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 16101]
private def z145 : Array Nat := #[0, 0, 18225, 0, 8910, 0, 18225, 0, 0, 0, 8181, 0, 8910, 0, 0, 0, 0, 18243, 15309, 0, 0, 0, 0, 18234, 0, 11835, 0, 0, 11826, 0, 8910, 0, 0, 0, 0, 10368, 8181, 0, 0, 0, 0, 10377, 0, 9693, 0, 0, 0, 10368, 0, 11835, 0, 10368, 0, 0, 11097, 0, 0, 0, 0, 8964, 0, 9693, 0, 0, 0, 8235, 0, 3141, 0, 8964, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 11898]
private theorem sf145 : (List.range 81).all (fun j => fast (81*145+j) (w145[j]?.getD 0) (z145[j]?.getD 0)) = true := by decide
private theorem s145 : shard 145 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf145) j hj)
private def w146 : Array Nat := #[0, 8829, 0, 8829, 0, 0, 0, 0, 16200, 8829, 0, 0, 0, 0, 16209, 0, 16209, 0, 0, 0, 16200, 0, 8838, 0, 16200, 0, 0, 8829, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 8964, 0, 8973, 0, 8964, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 16209, 0, 0, 18387, 0, 8937, 0, 15471, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 16254, 15471, 0, 0, 0, 0, 16254, 0, 16254, 0]
private def z146 : Array Nat := #[0, 11745, 0, 8829, 0, 0, 0, 0, 10368, 8100, 0, 0, 0, 0, 16209, 0, 16209, 0, 0, 0, 18234, 0, 11754, 0, 16200, 0, 0, 11016, 0, 0, 0, 0, 8964, 0, 3132, 0, 0, 0, 8964, 0, 16263, 0, 8964, 0, 0, 0, 8964, 0, 5193, 0, 0, 0, 0, 18396, 0, 0, 14742, 0, 8937, 0, 18387, 0, 0, 0, 8937, 0, 8883, 0, 0, 0, 0, 10422, 14742, 0, 0, 0, 0, 16254, 0, 16254, 0]
private theorem sf146 : (List.range 81).all (fun j => fast (81*146+j) (w146[j]?.getD 0) (z146[j]?.getD 0)) = true := by decide
private theorem s146 : shard 146 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf146) j hj)
private def w147 : Array Nat := #[0, 0, 18225, 0, 9234, 0, 15309, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 18243, 15309, 0, 0, 0, 0, 15318, 0, 18234, 0, 0, 12150, 0, 9234, 0, 0, 0, 0, 10692, 9234, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 0, 10692, 0, 10017, 0, 16524, 0, 0, 9234, 0, 0, 0, 0, 9288, 0, 3456, 0, 0, 0, 9288, 0, 3465, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 16101]
private def z147 : Array Nat := #[0, 0, 14580, 0, 12150, 0, 18225, 0, 0, 0, 12150, 0, 9234, 0, 0, 0, 0, 12411, 14580, 0, 0, 0, 0, 18234, 0, 18234, 0, 0, 12150, 0, 12150, 0, 0, 0, 0, 10260, 12150, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 0, 10692, 0, 10017, 0, 16092, 0, 0, 11421, 0, 0, 0, 0, 10017, 0, 12882, 0, 0, 0, 12204, 0, 3465, 0, 10017, 0, 0, 0, 10017, 0, 3456, 0, 0, 0, 0, 18288]
private theorem sf147 : (List.range 81).all (fun j => fast (81*147+j) (w147[j]?.getD 0) (z147[j]?.getD 0)) = true := by decide
private theorem s147 : shard 147 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf147) j hj)
private def w148 : Array Nat := #[0, 9234, 0, 9234, 0, 0, 0, 0, 16524, 9234, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 0, 16524, 0, 10125, 0, 16524, 0, 0, 11502, 0, 0, 0, 0, 9396, 0, 10125, 0, 0, 0, 12312, 0, 7992, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 18720, 0, 0, 18711, 0, 9396, 0, 18711, 0, 0, 0, 12312, 0, 9396, 0, 0, 0, 0, 16578, 15795, 0, 0, 0, 0, 16578, 0, 16578, 0]
private def z148 : Array Nat := #[0, 12150, 0, 3402, 0, 0, 0, 0, 10368, 9234, 0, 0, 0, 0, 16533, 0, 10377, 0, 0, 0, 10692, 0, 10125, 0, 16524, 0, 0, 12231, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 8667, 0, 7992, 0, 12312, 0, 0, 0, 12312, 0, 9396, 0, 0, 0, 0, 10377, 0, 0, 12879, 0, 12312, 0, 18711, 0, 0, 0, 8667, 0, 8667, 0, 0, 0, 0, 10422, 18711, 0, 0, 0, 0, 16578, 0, 10422, 0]
private theorem sf148 : (List.range 81).all (fun j => fast (81*148+j) (w148[j]?.getD 0) (z148[j]?.getD 0)) = true := by decide
private theorem s148 : shard 148 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf148) j hj)
private def w149 : Array Nat := #[2673, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 9396, 0, 9405, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 15480, 0, 0, 18711, 0, 12231, 0, 18711, 0, 0, 0, 12231, 0, 9315, 0, 0, 0, 0, 10854, 18711, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 12231, 0, 9315, 0, 0, 0, 0, 10854, 12231, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 10854, 0, 10152, 0, 16686, 0, 0]
private def z149 : Array Nat := #[5589, 0, 0, 0, 0, 9396, 0, 10125, 0, 0, 0, 8667, 0, 3573, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 18396, 0, 0, 12474, 0, 12231, 0, 12474, 0, 0, 0, 8694, 0, 12231, 0, 0, 0, 0, 10854, 18711, 0, 0, 0, 0, 10854, 0, 16254, 0, 0, 12312, 0, 12231, 0, 0, 0, 0, 10854, 8586, 0, 0, 0, 0, 10179, 0, 10152, 0, 0, 0, 10854, 0, 10098, 0, 10854, 0, 0]
private theorem sf149 : (List.range 81).all (fun j => fast (81*149+j) (w149[j]?.getD 0) (z149[j]?.getD 0)) = true := by decide
private theorem s149 : shard 149 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf149) j hj)
private def w150 : Array Nat := #[0, 8991, 0, 8991, 0, 0, 0, 0, 10692, 8991, 0, 0, 0, 0, 16533, 0, 16533, 0, 0, 0, 10692, 0, 3168, 0, 16524, 0, 0, 2430, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 9288, 0, 9297, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 18720, 0, 0, 15066, 0, 9261, 0, 18711, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10746, 18711, 0, 0, 0, 0, 16578, 0, 16578, 0]
private def z150 : Array Nat := #[0, 11907, 0, 3159, 0, 0, 0, 0, 10692, 8991, 0, 0, 0, 0, 10701, 0, 12168, 0, 0, 0, 10692, 0, 3168, 0, 10692, 0, 0, 5346, 0, 0, 0, 0, 9288, 0, 10017, 0, 0, 0, 8559, 0, 3465, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 12222, 0, 0, 12879, 0, 9261, 0, 12879, 0, 0, 0, 8532, 0, 9261, 0, 0, 0, 0, 10746, 15066, 0, 0, 0, 0, 10746, 0, 12186, 0]
private theorem sf150 : (List.range 81).all (fun j => fast (81*150+j) (w150[j]?.getD 0) (z150[j]?.getD 0)) = true := by decide
private theorem s150 : shard 150 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf150) j hj)
private def w151 : Array Nat := #[2430, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 8667, 0, 9405, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 16533, 0, 0, 18468, 0, 9153, 0, 18468, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 10854, 15552, 0, 0, 0, 0, 10854, 0, 10854, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 10854, 9153, 0, 0, 0, 0, 9936, 0, 10152, 0, 0, 0, 10854, 0, 10152, 0, 10854, 0, 0]
private def z151 : Array Nat := #[2430, 0, 0, 0, 0, 8667, 0, 12312, 0, 0, 0, 8667, 0, 9405, 0, 8667, 0, 0, 0, 8667, 0, 9396, 0, 0, 0, 0, 18720, 0, 0, 18468, 0, 12069, 0, 18387, 0, 0, 0, 12069, 0, 9153, 0, 0, 0, 0, 10746, 18468, 0, 0, 0, 0, 10854, 0, 10854, 0, 0, 12069, 0, 9153, 0, 0, 0, 0, 10719, 8424, 0, 0, 0, 0, 9936, 0, 9936, 0, 0, 0, 16335, 0, 9936, 0, 10854, 0, 0]
private theorem sf151 : (List.range 81).all (fun j => fast (81*151+j) (w151[j]?.getD 0) (z151[j]?.getD 0)) = true := by decide
private theorem s151 : shard 151 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf151) j hj)
private def w152 : Array Nat := #[0, 0, 18711, 0, 9315, 0, 18711, 0, 0, 0, 12231, 0, 9315, 0, 0, 0, 0, 10854, 15795, 0, 0, 0, 0, 16686, 0, 16686, 0, 0, 11988, 0, 9072, 0, 0, 0, 0, 10773, 9072, 0, 0, 0, 0, 10098, 0, 10098, 0, 0, 0, 10773, 0, 10098, 0, 10773, 0, 0, 11502, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 9423, 0, 9432, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 16740]
private def z152 : Array Nat := #[0, 0, 12879, 0, 12231, 0, 18711, 0, 0, 0, 8586, 0, 8586, 0, 0, 0, 0, 10854, 18711, 0, 0, 0, 0, 18720, 0, 10854, 0, 0, 11988, 0, 11988, 0, 0, 0, 0, 10854, 11988, 0, 0, 0, 0, 10782, 0, 9936, 0, 0, 0, 10611, 0, 10098, 0, 10773, 0, 0, 8586, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 8640, 0, 9432, 0, 9423, 0, 0, 0, 9423, 0, 9369, 0, 0, 0, 0, 10908]
private theorem sf152 : (List.range 81).all (fun j => fast (81*152+j) (w152[j]?.getD 0) (z152[j]?.getD 0)) = true := by decide
private theorem s152 : shard 152 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf152) j hj)
private def w153 : Array Nat := #[0, 0, 13851, 0, 13854, 0, 15309, 0, 0, 0, 15318, 0, 15318, 0, 0, 0, 0, 13869, 15309, 0, 0, 0, 0, 15318, 0, 2925, 0, 0, 13176, 0, 13176, 0, 0, 0, 0, 13854, 13176, 0, 0, 0, 0, 13194, 0, 2259, 0, 0, 0, 17505, 0, 2250, 0, 17505, 0, 0, 17496, 0, 0, 0, 0, 15363, 0, 2970, 0, 0, 0, 13905, 0, 15372, 0, 15363, 0, 0, 0, 15363, 0, 15363, 0, 0, 0, 0, 2979]
private def z153 : Array Nat := #[0, 0, 13851, 0, 11667, 0, 2916, 0, 0, 0, 2925, 0, 15318, 0, 0, 0, 0, 11682, 13851, 0, 0, 0, 0, 2925, 0, 2925, 0, 0, 8802, 0, 2241, 0, 0, 0, 0, 11667, 13176, 0, 0, 0, 0, 8820, 0, 2988, 0, 0, 0, 5112, 0, 2250, 0, 2925, 0, 0, 12393, 0, 0, 0, 0, 2970, 0, 2970, 0, 0, 0, 13905, 0, 2979, 0, 2970, 0, 0, 0, 2970, 0, 15363, 0, 0, 0, 0, 2979]
private theorem sf153 : (List.range 81).all (fun j => fast (81*153+j) (w153[j]?.getD 0) (z153[j]?.getD 0)) = true := by decide
private theorem s153 : shard 153 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf153) j hj)
private def w154 : Array Nat := #[0, 13284, 0, 13284, 0, 0, 0, 0, 17499, 13284, 0, 0, 0, 0, 13302, 0, 8928, 0, 0, 0, 15318, 0, 13293, 0, 15318, 0, 0, 17577, 0, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 14013, 0, 8964, 0, 14013, 0, 0, 0, 14013, 0, 15471, 0, 0, 0, 0, 18234, 0, 0, 14013, 0, 8937, 0, 14013, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 9693, 14013, 0, 0, 0, 0, 9693, 0, 9693, 0]
private def z154 : Array Nat := #[0, 11097, 0, 13284, 0, 0, 0, 0, 13854, 14013, 0, 0, 0, 0, 11115, 0, 11115, 0, 0, 0, 17505, 0, 8919, 0, 2925, 0, 0, 5184, 0, 0, 0, 0, 14013, 0, 11826, 0, 0, 0, 13905, 0, 8964, 0, 14013, 0, 0, 0, 14013, 0, 14013, 0, 0, 0, 0, 11835, 0, 0, 13878, 0, 8937, 0, 14013, 0, 0, 0, 7506, 0, 8964, 0, 0, 0, 0, 9693, 14013, 0, 0, 0, 0, 14022, 0, 9693, 0]
private theorem sf154 : (List.range 81).all (fun j => fast (81*154+j) (w154[j]?.getD 0) (z154[j]?.getD 0)) = true := by decide
private theorem s154 : shard 154 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf154) j hj)
private def w155 : Array Nat := #[17496, 0, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 14013, 0, 15480, 0, 15471, 0, 0, 0, 15471, 0, 15471, 0, 0, 0, 0, 15480, 0, 0, 13932, 0, 8883, 0, 13932, 0, 0, 0, 8883, 0, 8883, 0, 0, 0, 0, 9693, 13932, 0, 0, 0, 0, 13941, 0, 9693, 0, 0, 13311, 0, 13311, 0, 0, 0, 0, 15525, 13311, 0, 0, 0, 0, 15534, 0, 15534, 0, 0, 0, 15525, 0, 13320, 0, 15525, 0, 0]
private def z155 : Array Nat := #[17496, 0, 0, 0, 0, 14013, 0, 3078, 0, 0, 0, 14013, 0, 15480, 0, 14013, 0, 0, 0, 14013, 0, 15471, 0, 0, 0, 0, 3087, 0, 0, 11745, 0, 8883, 0, 11745, 0, 0, 0, 7425, 0, 8883, 0, 0, 0, 0, 16209, 13932, 0, 0, 0, 0, 11754, 0, 3087, 0, 0, 13311, 0, 13311, 0, 0, 0, 0, 3132, 13311, 0, 0, 0, 0, 15534, 0, 3141, 0, 0, 0, 14067, 0, 2385, 0, 15525, 0, 0]
private theorem sf155 : (List.range 81).all (fun j => fast (81*155+j) (w155[j]?.getD 0) (z155[j]?.getD 0)) = true := by decide
private theorem s155 : shard 155 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf155) j hj)
private def w156 : Array Nat := #[0, 9234, 0, 13608, 0, 0, 0, 0, 13854, 13608, 0, 0, 0, 0, 9252, 0, 11439, 0, 0, 0, 17505, 0, 2682, 0, 15318, 0, 0, 17739, 0, 0, 0, 0, 14337, 0, 3402, 0, 0, 0, 14337, 0, 9288, 0, 14337, 0, 0, 0, 14337, 0, 15795, 0, 0, 0, 0, 18234, 0, 0, 14337, 0, 9261, 0, 14337, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10017, 14337, 0, 0, 0, 0, 10017, 0, 10017, 0]
private def z156 : Array Nat := #[0, 11421, 0, 9234, 0, 0, 0, 0, 12396, 11421, 0, 0, 0, 0, 11439, 0, 7779, 0, 0, 0, 13860, 0, 3411, 0, 17505, 0, 0, 17739, 0, 0, 0, 0, 12150, 0, 2970, 0, 0, 0, 12150, 0, 9288, 0, 12150, 0, 0, 0, 12150, 0, 3402, 0, 0, 0, 0, 18234, 0, 0, 12150, 0, 9261, 0, 12150, 0, 0, 0, 7803, 0, 9261, 0, 0, 0, 0, 10017, 14337, 0, 0, 0, 0, 10017, 0, 2952, 0]
private theorem sf156 : (List.range 81).all (fun j => fast (81*156+j) (w156[j]?.getD 0) (z156[j]?.getD 0)) = true := by decide
private theorem s156 : shard 156 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf156) j hj)
private def w157 : Array Nat := #[17739, 0, 0, 0, 0, 15795, 0, 3402, 0, 0, 0, 14337, 0, 9396, 0, 15795, 0, 0, 0, 15795, 0, 15795, 0, 0, 0, 0, 18234, 0, 0, 14337, 0, 9396, 0, 3402, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 10125, 15795, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 11583, 0, 13770, 0, 0, 0, 0, 3456, 11583, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 15849, 0, 9450, 0, 15849, 0, 0]
private def z157 : Array Nat := #[17739, 0, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 14337, 0, 7938, 0, 3402, 0, 0, 0, 3402, 0, 15795, 0, 0, 0, 0, 18234, 0, 0, 12150, 0, 7965, 0, 3402, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 10017, 3402, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 7938, 0, 11583, 0, 0, 0, 0, 3456, 7938, 0, 0, 0, 0, 7992, 0, 10179, 0, 0, 0, 3456, 0, 9450, 0, 3456, 0, 0]
private theorem sf157 : (List.range 81).all (fun j => fast (81*157+j) (w157[j]?.getD 0) (z157[j]?.getD 0)) = true := by decide
private theorem s157 : shard 157 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf157) j hj)
private def w158 : Array Nat := #[0, 0, 14337, 0, 9315, 0, 3402, 0, 0, 0, 7857, 0, 9315, 0, 0, 0, 0, 10125, 15795, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 11502, 0, 9315, 0, 0, 0, 0, 14499, 11502, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 14499, 0, 9450, 0, 15957, 0, 0, 17982, 0, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 14499, 0, 9423, 0, 14499, 0, 0, 0, 14499, 0, 15957, 0, 0, 0, 0, 16254]
private def z158 : Array Nat := #[0, 0, 12150, 0, 9396, 0, 3402, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 10125, 3402, 0, 0, 0, 0, 3411, 0, 10125, 0, 0, 12231, 0, 11502, 0, 0, 0, 0, 10125, 7857, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 14499, 0, 9450, 0, 3564, 0, 0, 5589, 0, 0, 0, 0, 14499, 0, 12312, 0, 0, 0, 12204, 0, 9423, 0, 14499, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 0, 16254]
private theorem sf158 : (List.range 81).all (fun j => fast (81*158+j) (w158[j]?.getD 0) (z158[j]?.getD 0)) = true := by decide
private theorem s158 : shard 158 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf158) j hj)
private def w159 : Array Nat := #[17496, 0, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 14337, 0, 15804, 0, 14337, 0, 0, 0, 14337, 0, 15795, 0, 0, 0, 0, 14346, 0, 0, 14094, 0, 9045, 0, 3159, 0, 0, 0, 9045, 0, 9045, 0, 0, 0, 0, 10017, 15552, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 13635, 0, 13635, 0, 0, 0, 0, 14391, 13635, 0, 0, 0, 0, 15858, 0, 3465, 0, 0, 0, 14391, 0, 13644, 0, 15849, 0, 0]
private def z159 : Array Nat := #[17496, 0, 0, 0, 0, 14337, 0, 12150, 0, 0, 0, 14346, 0, 3411, 0, 14337, 0, 0, 0, 14337, 0, 14337, 0, 0, 0, 0, 12159, 0, 0, 11907, 0, 9288, 0, 3159, 0, 0, 0, 9045, 0, 9045, 0, 0, 0, 0, 10017, 3159, 0, 0, 0, 0, 3168, 0, 10017, 0, 0, 11448, 0, 13635, 0, 0, 0, 0, 10017, 14364, 0, 0, 0, 0, 3465, 0, 3465, 0, 0, 0, 14391, 0, 9270, 0, 3456, 0, 0]
private theorem sf159 : (List.range 81).all (fun j => fast (81*159+j) (w159[j]?.getD 0) (z159[j]?.getD 0)) = true := by decide
private theorem s159 : shard 159 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf159) j hj)
private def w160 : Array Nat := #[0, 0, 15552, 0, 9153, 0, 15552, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 10125, 15552, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 9153, 0, 13527, 0, 0, 0, 0, 14499, 13527, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 14499, 0, 9450, 0, 14499, 0, 0, 17739, 0, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 14364, 0, 9423, 0, 14499, 0, 0, 0, 14499, 0, 14499, 0, 0, 0, 0, 16578]
private def z160 : Array Nat := #[0, 0, 3159, 0, 9153, 0, 3159, 0, 0, 0, 7695, 0, 9153, 0, 0, 0, 0, 16533, 15552, 0, 0, 0, 0, 3168, 0, 10125, 0, 0, 11340, 0, 9153, 0, 0, 0, 0, 12312, 11340, 0, 0, 0, 0, 14508, 0, 7992, 0, 0, 0, 14391, 0, 9450, 0, 14499, 0, 0, 17739, 0, 0, 0, 0, 14364, 0, 12312, 0, 0, 0, 14364, 0, 9207, 0, 14364, 0, 0, 0, 14364, 0, 14499, 0, 0, 0, 0, 16578]
private theorem sf160 : (List.range 81).all (fun j => fast (81*160+j) (w160[j]?.getD 0) (z160[j]?.getD 0)) = true := by decide
private theorem s160 : shard 160 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf160) j hj)
private def w161 : Array Nat := #[0, 11502, 0, 13689, 0, 0, 0, 0, 14499, 11502, 0, 0, 0, 0, 15966, 0, 15966, 0, 0, 0, 14499, 0, 9324, 0, 15957, 0, 0, 17739, 0, 0, 0, 0, 14418, 0, 12231, 0, 0, 0, 12231, 0, 9369, 0, 14418, 0, 0, 0, 14418, 0, 14418, 0, 0, 0, 0, 16686, 0, 0, 12231, 0, 9342, 0, 14418, 0, 0, 0, 7884, 0, 9342, 0, 0, 0, 0, 10152, 14418, 0, 0, 0, 0, 10098, 0, 10152, 0]
private def z161 : Array Nat := #[0, 7857, 0, 11502, 0, 0, 0, 0, 14499, 7857, 0, 0, 0, 0, 14508, 0, 3573, 0, 0, 0, 14499, 0, 11511, 0, 14499, 0, 0, 5346, 0, 0, 0, 0, 12231, 0, 12231, 0, 0, 0, 14256, 0, 7911, 0, 12231, 0, 0, 0, 12231, 0, 14418, 0, 0, 0, 0, 12240, 0, 0, 14256, 0, 7884, 0, 12231, 0, 0, 0, 7884, 0, 9126, 0, 0, 0, 0, 9936, 14256, 0, 0, 0, 0, 10098, 0, 10098, 0]
private theorem sf161 : (List.range 81).all (fun j => fast (81*161+j) (w161[j]?.getD 0) (z161[j]?.getD 0)) = true := by decide
private theorem s161 : shard 161 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf161) j hj)
private def w162 : Array Nat := #[0, 0, 6561, 0, 6564, 0, 6561, 0, 0, 0, 6570, 0, 6570, 0, 0, 0, 0, 6579, 6561, 0, 0, 0, 0, 6570, 0, 6564, 0, 0, 54, 0, 54, 0, 0, 0, 0, 6564, 54, 0, 0, 0, 0, 72, 0, 72, 0, 0, 0, 6570, 0, 63, 0, 13131, 0, 0, 13122, 0, 0, 0, 0, 6615, 0, 30, 0, 0, 0, 6615, 0, 45, 0, 6615, 0, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 6633]
private def z162 : Array Nat := #[0, 0, 6561, 0, 6, 0, 0, 0, 0, 0, 18, 0, 18, 0, 0, 0, 0, 6576, 6561, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 54, 0, 0, 0, 0, 0, 0, 6621, 6615, 0, 0, 0, 0, 72, 0, 57, 0, 0, 0, 72, 0, 75, 0, 72, 0, 0, 0, 0, 0, 0, 0, 6621, 0, 30, 0, 0, 0, 6615, 0, 45, 0, 45, 0, 0, 0, 36, 0, 13131, 0, 0, 0, 0, 6618]
private theorem sf162 : (List.range 81).all (fun j => fast (81*162+j) (w162[j]?.getD 0) (z162[j]?.getD 0)) = true := by decide
private theorem s162 : shard 162 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf162) j hj)
private def w163 : Array Nat := #[0, 162, 0, 162, 0, 0, 0, 0, 6564, 162, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 6570, 0, 171, 0, 13131, 0, 0, 13203, 0, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 6723, 0, 6732, 0, 6723, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 6732, 0, 0, 6723, 0, 6726, 0, 6723, 0, 0, 0, 6732, 0, 6732, 0, 0, 0, 0, 6741, 6723, 0, 0, 0, 0, 6732, 0, 6732, 0]
private def z163 : Array Nat := #[0, 162, 0, 6723, 0, 0, 0, 0, 6564, 6723, 0, 0, 0, 0, 180, 0, 180, 0, 0, 0, 13131, 0, 171, 0, 180, 0, 0, 6723, 0, 0, 0, 0, 6723, 0, 138, 0, 0, 0, 6615, 0, 207, 0, 6723, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 6618, 0, 0, 6588, 0, 114, 0, 6723, 0, 0, 0, 6732, 0, 6732, 0, 0, 0, 0, 6591, 6723, 0, 0, 0, 0, 6732, 0, 6591, 0]
private theorem sf163 : (List.range 81).all (fun j => fast (81*163+j) (w163[j]?.getD 0) (z163[j]?.getD 0)) = true := by decide
private theorem s163 : shard 163 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf163) j hj)
private def w164 : Array Nat := #[13122, 0, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 6723, 0, 6732, 0, 6723, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 6732, 0, 0, 6642, 0, 6726, 0, 6642, 0, 0, 0, 6651, 0, 6651, 0, 0, 0, 0, 6741, 6642, 0, 0, 0, 0, 6651, 0, 6759, 0, 0, 189, 0, 6750, 0, 0, 0, 0, 6777, 6750, 0, 0, 0, 0, 6786, 0, 207, 0, 0, 0, 6777, 0, 198, 0, 6777, 0, 0]
private def z164 : Array Nat := #[13122, 0, 0, 0, 0, 6723, 0, 6726, 0, 0, 0, 6723, 0, 99, 0, 6723, 0, 0, 0, 6723, 0, 90, 0, 0, 0, 0, 6741, 0, 0, 6723, 0, 6753, 0, 6750, 0, 0, 0, 6759, 0, 99, 0, 0, 0, 0, 6768, 6642, 0, 0, 0, 0, 6759, 0, 6726, 0, 0, 6750, 0, 135, 0, 0, 0, 0, 141, 135, 0, 0, 0, 0, 6768, 0, 207, 0, 0, 0, 6777, 0, 210, 0, 13293, 0, 0]
private theorem sf164 : (List.range 81).all (fun j => fast (81*164+j) (w164[j]?.getD 0) (z164[j]?.getD 0)) = true := by decide
private theorem s164 : shard 164 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf164) j hj)
private def w165 : Array Nat := #[0, 486, 0, 486, 0, 0, 0, 0, 6564, 486, 0, 0, 0, 0, 504, 0, 504, 0, 0, 0, 6570, 0, 495, 0, 6570, 0, 0, 13365, 0, 0, 0, 0, 7047, 0, 6615, 0, 0, 0, 7047, 0, 6624, 0, 7047, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 6624, 0, 0, 7047, 0, 6591, 0, 7047, 0, 0, 0, 7056, 0, 7056, 0, 0, 0, 0, 6606, 7047, 0, 0, 0, 0, 7056, 0, 6597, 0]
private def z165 : Array Nat := #[0, 486, 0, 486, 0, 0, 0, 0, 492, 486, 0, 0, 0, 0, 504, 0, 6573, 0, 0, 0, 6570, 0, 492, 0, 13131, 0, 0, 13365, 0, 0, 0, 0, 6615, 0, 6618, 0, 0, 0, 6615, 0, 531, 0, 6615, 0, 0, 0, 6615, 0, 13158, 0, 0, 0, 0, 6633, 0, 0, 6588, 0, 6591, 0, 6588, 0, 0, 0, 6597, 0, 504, 0, 0, 0, 0, 6606, 7047, 0, 0, 0, 0, 6597, 0, 6591, 0]
private theorem sf165 : (List.range 81).all (fun j => fast (81*165+j) (w165[j]?.getD 0) (z165[j]?.getD 0)) = true := by decide
private theorem s165 : shard 165 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf165) j hj)
private def w166 : Array Nat := #[13365, 0, 0, 0, 0, 7047, 0, 6723, 0, 0, 0, 7047, 0, 6732, 0, 7047, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 6732, 0, 0, 7047, 0, 6726, 0, 6723, 0, 0, 0, 6732, 0, 6732, 0, 0, 0, 0, 6741, 7047, 0, 0, 0, 0, 6732, 0, 6732, 0, 0, 648, 0, 648, 0, 0, 0, 0, 6777, 648, 0, 0, 0, 0, 6786, 0, 6786, 0, 0, 0, 7101, 0, 657, 0, 6777, 0, 0]
private def z166 : Array Nat := #[13365, 0, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 7047, 0, 6732, 0, 6723, 0, 0, 0, 6723, 0, 13212, 0, 0, 0, 0, 6732, 0, 0, 6966, 0, 6780, 0, 6723, 0, 0, 0, 6732, 0, 6732, 0, 0, 0, 0, 6795, 6723, 0, 0, 0, 0, 6732, 0, 6759, 0, 0, 513, 0, 648, 0, 0, 0, 0, 6777, 7074, 0, 0, 0, 0, 6786, 0, 207, 0, 0, 0, 6777, 0, 657, 0, 6777, 0, 0]
private theorem sf166 : (List.range 81).all (fun j => fast (81*166+j) (w166[j]?.getD 0) (z166[j]?.getD 0)) = true := by decide
private theorem s166 : shard 166 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf166) j hj)
private def w167 : Array Nat := #[0, 0, 7047, 0, 6645, 0, 6642, 0, 0, 0, 6651, 0, 6651, 0, 0, 0, 0, 6660, 7047, 0, 0, 0, 0, 6651, 0, 6651, 0, 0, 567, 0, 567, 0, 0, 0, 0, 7209, 567, 0, 0, 0, 0, 7218, 0, 6786, 0, 0, 0, 7209, 0, 576, 0, 7209, 0, 0, 13608, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7218]
private def z167 : Array Nat := #[0, 0, 6723, 0, 6726, 0, 6642, 0, 0, 0, 6651, 0, 6651, 0, 0, 0, 0, 6741, 6642, 0, 0, 0, 0, 6651, 0, 6726, 0, 0, 675, 0, 567, 0, 0, 0, 0, 6777, 7236, 0, 0, 0, 0, 693, 0, 693, 0, 0, 0, 7209, 0, 684, 0, 6759, 0, 0, 13527, 0, 0, 0, 0, 7209, 0, 6750, 0, 0, 0, 7020, 0, 126, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 6759]
private theorem sf167 : (List.range 81).all (fun j => fast (81*167+j) (w167[j]?.getD 0) (z167[j]?.getD 0)) = true := by decide
private theorem s167 : shard 167 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf167) j hj)
private def w168 : Array Nat := #[13122, 0, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 7047, 0, 7056, 0, 7047, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 7056, 0, 0, 6804, 0, 7077, 0, 7047, 0, 0, 0, 7056, 0, 7056, 0, 0, 0, 0, 7092, 6804, 0, 0, 0, 0, 7056, 0, 7083, 0, 0, 513, 0, 513, 0, 0, 0, 0, 7101, 513, 0, 0, 0, 0, 7110, 0, 531, 0, 0, 0, 7101, 0, 522, 0, 7101, 0, 0]
private def z168 : Array Nat := #[13122, 0, 0, 0, 0, 7047, 0, 246, 0, 0, 0, 7056, 0, 249, 0, 7047, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 7053, 0, 0, 6615, 0, 249, 0, 7074, 0, 0, 0, 7083, 0, 7083, 0, 0, 0, 0, 6618, 7047, 0, 0, 0, 0, 7083, 0, 6618, 0, 0, 513, 0, 7074, 0, 0, 0, 0, 6618, 7074, 0, 0, 0, 0, 531, 0, 531, 0, 0, 0, 7101, 0, 522, 0, 531, 0, 0]
private theorem sf168 : (List.range 81).all (fun j => fast (81*168+j) (w168[j]?.getD 0) (z168[j]?.getD 0)) = true := by decide
private theorem s168 : shard 168 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf168) j hj)
private def w169 : Array Nat := #[0, 0, 6804, 0, 7050, 0, 7047, 0, 0, 0, 7056, 0, 7056, 0, 0, 0, 0, 7065, 6804, 0, 0, 0, 0, 7056, 0, 6732, 0, 0, 405, 0, 405, 0, 0, 0, 0, 7209, 405, 0, 0, 0, 0, 7218, 0, 7218, 0, 0, 0, 7209, 0, 414, 0, 7209, 0, 0, 13365, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7074, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7218]
private def z169 : Array Nat := #[0, 0, 7047, 0, 6726, 0, 6723, 0, 0, 0, 6732, 0, 7218, 0, 0, 0, 0, 6741, 7047, 0, 0, 0, 0, 6732, 0, 7050, 0, 0, 405, 0, 405, 0, 0, 0, 0, 6618, 405, 0, 0, 0, 0, 7218, 0, 234, 0, 0, 0, 7101, 0, 684, 0, 7209, 0, 0, 13365, 0, 0, 0, 0, 7074, 0, 13152, 0, 0, 0, 7074, 0, 7218, 0, 7074, 0, 0, 0, 7074, 0, 7209, 0, 0, 0, 0, 7092]
private theorem sf169 : (List.range 81).all (fun j => fast (81*169+j) (w169[j]?.getD 0) (z169[j]?.getD 0)) = true := by decide
private theorem s169 : shard 169 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf169) j hj)
private def w170 : Array Nat := #[0, 567, 0, 567, 0, 0, 0, 0, 7209, 567, 0, 0, 0, 0, 7218, 0, 7218, 0, 0, 0, 7209, 0, 576, 0, 7209, 0, 0, 13365, 0, 0, 0, 0, 7128, 0, 7236, 0, 0, 0, 6966, 0, 7137, 0, 7128, 0, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 7245, 0, 0, 6966, 0, 6969, 0, 7128, 0, 0, 0, 7137, 0, 7137, 0, 0, 0, 0, 6984, 7128, 0, 0, 0, 0, 7137, 0, 7218, 0]
private def z170 : Array Nat := #[0, 405, 0, 567, 0, 0, 0, 0, 7209, 6966, 0, 0, 0, 0, 7218, 0, 408, 0, 0, 0, 7209, 0, 576, 0, 7209, 0, 0, 324, 0, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 6966, 0, 7245, 0, 7236, 0, 0, 0, 7236, 0, 7128, 0, 0, 0, 0, 7245, 0, 0, 6966, 0, 6753, 0, 7209, 0, 0, 0, 7218, 0, 7137, 0, 0, 0, 0, 6768, 6966, 0, 0, 0, 0, 7218, 0, 6969, 0]
private theorem sf170 : (List.range 81).all (fun j => fast (81*170+j) (w170[j]?.getD 0) (z170[j]?.getD 0)) = true := by decide
private theorem s170 : shard 170 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf170) j hj)
private def w171 : Array Nat := #[0, 6561, 0, 6561, 0, 0, 0, 0, 6564, 6561, 0, 0, 0, 0, 6579, 0, 13869, 0, 0, 0, 6570, 0, 13860, 0, 13860, 0, 0, 6561, 0, 0, 0, 0, 7344, 0, 7344, 0, 0, 0, 7344, 0, 7353, 0, 7344, 0, 0, 0, 7344, 0, 7344, 0, 0, 0, 0, 7362, 0, 0, 6615, 0, 7347, 0, 7344, 0, 0, 0, 7353, 0, 7353, 0, 0, 0, 0, 7362, 6615, 0, 0, 0, 0, 7353, 0, 13914, 0]
private def z171 : Array Nat := #[0, 1458, 0, 13851, 0, 0, 0, 0, 1461, 6561, 0, 0, 0, 0, 1476, 0, 1461, 0, 0, 0, 1467, 0, 13860, 0, 13860, 0, 0, 1458, 0, 0, 0, 0, 7344, 0, 1461, 0, 0, 0, 7344, 0, 801, 0, 7344, 0, 0, 0, 7344, 0, 13860, 0, 0, 0, 0, 7362, 0, 0, 7344, 0, 33, 0, 13905, 0, 0, 0, 13914, 0, 13914, 0, 0, 0, 0, 1515, 7344, 0, 0, 0, 0, 13914, 0, 7347, 0]
private theorem sf171 : (List.range 81).all (fun j => fast (81*171+j) (w171[j]?.getD 0) (z171[j]?.getD 0)) = true := by decide
private theorem s171 : shard 171 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf171) j hj)
private def w172 : Array Nat := #[6561, 0, 0, 0, 0, 7452, 0, 7452, 0, 0, 0, 7452, 0, 7461, 0, 7452, 0, 0, 0, 7452, 0, 7452, 0, 0, 0, 0, 7470, 0, 0, 6723, 0, 945, 0, 6723, 0, 0, 0, 945, 0, 7506, 0, 0, 0, 0, 7470, 6723, 0, 0, 0, 0, 6732, 0, 7461, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 7506, 6723, 0, 0, 0, 0, 7506, 0, 7506, 0, 0, 0, 8073, 0, 7506, 0, 7506, 0, 0]
private def z172 : Array Nat := #[13851, 0, 0, 0, 0, 7452, 0, 7452, 0, 0, 0, 1476, 0, 7461, 0, 7452, 0, 0, 0, 7452, 0, 13860, 0, 0, 0, 0, 8022, 0, 0, 1620, 0, 7506, 0, 7452, 0, 0, 0, 7506, 0, 7461, 0, 0, 0, 0, 1638, 6723, 0, 0, 0, 0, 7461, 0, 963, 0, 0, 1620, 0, 6723, 0, 0, 0, 0, 7506, 6588, 0, 0, 0, 0, 7506, 0, 7506, 0, 0, 0, 7506, 0, 7506, 0, 7506, 0, 0]
private theorem sf172 : (List.range 81).all (fun j => fast (81*172+j) (w172[j]?.getD 0) (z172[j]?.getD 0)) = true := by decide
private theorem s172 : shard 172 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf172) j hj)
private def w173 : Array Nat := #[0, 0, 6723, 0, 6726, 0, 6723, 0, 0, 0, 6732, 0, 6732, 0, 0, 0, 0, 6741, 6723, 0, 0, 0, 0, 6732, 0, 7461, 0, 0, 1539, 0, 6642, 0, 0, 0, 0, 8181, 6642, 0, 0, 0, 0, 7506, 0, 7506, 0, 0, 0, 8181, 0, 7506, 0, 8181, 0, 0, 6642, 0, 0, 0, 0, 7479, 0, 7479, 0, 0, 0, 7479, 0, 7488, 0, 7479, 0, 0, 0, 7479, 0, 7425, 0, 0, 0, 0, 8190]
private def z173 : Array Nat := #[0, 0, 6723, 0, 7455, 0, 7452, 0, 0, 0, 7461, 0, 99, 0, 0, 0, 0, 7470, 6723, 0, 0, 0, 0, 7461, 0, 14022, 0, 0, 1539, 0, 1539, 0, 0, 0, 0, 7506, 1539, 0, 0, 0, 0, 1557, 0, 7506, 0, 0, 0, 8181, 0, 14049, 0, 14049, 0, 0, 1539, 0, 0, 0, 0, 7425, 0, 7479, 0, 0, 0, 7506, 0, 855, 0, 7425, 0, 0, 0, 7425, 0, 7425, 0, 0, 0, 0, 7497]
private theorem sf173 : (List.range 81).all (fun j => fast (81*173+j) (w173[j]?.getD 0) (z173[j]?.getD 0)) = true := by decide
private theorem s173 : shard 173 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf173) j hj)
private def w174 : Array Nat := #[6561, 0, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 7776, 0, 7785, 0, 7776, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 0, 8028, 0, 0, 7776, 0, 1269, 0, 7776, 0, 0, 0, 1269, 0, 1269, 0, 0, 0, 0, 1962, 7047, 0, 0, 0, 0, 7785, 0, 7353, 0, 0, 1944, 0, 7047, 0, 0, 0, 0, 8073, 7047, 0, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 8073, 0, 7830, 0, 8073, 0, 0]
private def z174 : Array Nat := #[6561, 0, 0, 0, 0, 7776, 0, 1461, 0, 0, 0, 8028, 0, 1233, 0, 7776, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 0, 8022, 0, 0, 1944, 0, 1269, 0, 7344, 0, 0, 0, 1269, 0, 7830, 0, 0, 0, 0, 7362, 7776, 0, 0, 0, 0, 7353, 0, 13914, 0, 0, 1944, 0, 1944, 0, 0, 0, 0, 8076, 1944, 0, 0, 0, 0, 7830, 0, 1503, 0, 0, 0, 8073, 0, 13887, 0, 14589, 0, 0]
private theorem sf174 : (List.range 81).all (fun j => fast (81*174+j) (w174[j]?.getD 0) (z174[j]?.getD 0)) = true := by decide
private theorem s174 : shard 174 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf174) j hj)
private def w175 : Array Nat := #[0, 0, 7047, 0, 1377, 0, 7776, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 0, 7794, 7047, 0, 0, 0, 0, 7785, 0, 14346, 0, 0, 2025, 0, 14418, 0, 0, 0, 0, 8181, 2025, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 8505, 0, 7938, 0, 8181, 0, 0, 7047, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7803, 0, 7947, 0, 7938, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 8190]
private def z175 : Array Nat := #[0, 0, 7776, 0, 1377, 0, 14337, 0, 0, 0, 14346, 0, 7938, 0, 0, 0, 0, 1638, 7776, 0, 0, 0, 0, 14346, 0, 7461, 0, 0, 1863, 0, 14256, 0, 0, 0, 0, 8181, 2025, 0, 0, 0, 0, 7830, 0, 7506, 0, 0, 0, 8181, 0, 7938, 0, 8181, 0, 0, 1944, 0, 0, 0, 0, 7803, 0, 7479, 0, 0, 0, 7803, 0, 7947, 0, 7803, 0, 0, 0, 7803, 0, 7938, 0, 0, 0, 0, 8190]
private theorem sf175 : (List.range 81).all (fun j => fast (81*175+j) (w175[j]?.getD 0) (z175[j]?.getD 0)) = true := by decide
private theorem s175 : shard 175 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf175) j hj)
private def w176 : Array Nat := #[0, 14337, 0, 14337, 0, 0, 0, 0, 8181, 7047, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 8181, 0, 7938, 0, 8181, 0, 0, 14337, 0, 0, 0, 0, 7857, 0, 7938, 0, 0, 0, 7938, 0, 7866, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 8109, 0, 0, 7209, 0, 1404, 0, 7209, 0, 0, 0, 1404, 0, 7965, 0, 0, 0, 0, 7992, 7209, 0, 0, 0, 0, 7992, 0, 7992, 0]
private def z176 : Array Nat := #[0, 1539, 0, 14337, 0, 0, 0, 0, 8181, 1944, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7938, 0, 7938, 0, 7938, 0, 0, 1539, 0, 0, 0, 0, 7938, 0, 7965, 0, 0, 0, 7830, 0, 7974, 0, 7938, 0, 0, 0, 7938, 0, 7857, 0, 0, 0, 0, 8217, 0, 0, 2106, 0, 7965, 0, 7938, 0, 0, 0, 7965, 0, 1350, 0, 0, 0, 0, 7992, 7209, 0, 0, 0, 0, 7992, 0, 7488, 0]
private theorem sf176 : (List.range 81).all (fun j => fast (81*176+j) (w176[j]?.getD 0) (z176[j]?.getD 0)) = true := by decide
private theorem s176 : shard 176 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf176) j hj)
private def w177 : Array Nat := #[0, 0, 7047, 0, 7779, 0, 7047, 0, 0, 0, 7056, 0, 7056, 0, 0, 0, 0, 7794, 7047, 0, 0, 0, 0, 7056, 0, 7785, 0, 0, 14094, 0, 14094, 0, 0, 0, 0, 8505, 6804, 0, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 8505, 0, 7830, 0, 8505, 0, 0, 6804, 0, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 7803, 0, 7812, 0, 7803, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 0, 8514]
private def z177 : Array Nat := #[0, 0, 1944, 0, 1947, 0, 7776, 0, 0, 0, 7785, 0, 7785, 0, 0, 0, 0, 1962, 7047, 0, 0, 0, 0, 7785, 0, 1947, 0, 0, 1971, 0, 14094, 0, 0, 0, 0, 7830, 1701, 0, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 8505, 0, 7830, 0, 7830, 0, 0, 1701, 0, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 7587, 0, 7812, 0, 7803, 0, 0, 0, 7803, 0, 7830, 0, 0, 0, 0, 8076]
private theorem sf177 : (List.range 81).all (fun j => fast (81*177+j) (w177[j]?.getD 0) (z177[j]?.getD 0)) = true := by decide
private theorem s177 : shard 177 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf177) j hj)
private def w178 : Array Nat := #[0, 14094, 0, 14094, 0, 0, 0, 0, 8505, 6804, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 8505, 0, 7938, 0, 8505, 0, 0, 14094, 0, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 7695, 0, 7704, 0, 7695, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 8190, 0, 0, 2106, 0, 1404, 0, 7209, 0, 0, 0, 7965, 0, 7965, 0, 0, 0, 0, 7992, 7209, 0, 0, 0, 0, 7992, 0, 7992, 0]
private def z178 : Array Nat := #[0, 14094, 0, 14094, 0, 0, 0, 0, 14583, 14094, 0, 0, 0, 0, 7947, 0, 7947, 0, 0, 0, 8505, 0, 7938, 0, 7938, 0, 0, 14094, 0, 0, 0, 0, 7695, 0, 7506, 0, 0, 0, 7587, 0, 7947, 0, 7695, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 7848, 0, 0, 7074, 0, 7965, 0, 2106, 0, 0, 0, 1188, 0, 7749, 0, 0, 0, 0, 7821, 8667, 0, 0, 0, 0, 7992, 0, 7992, 0]
private theorem sf178 : (List.range 81).all (fun j => fast (81*178+j) (w178[j]?.getD 0) (z178[j]?.getD 0)) = true := by decide
private theorem s178 : shard 178 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf178) j hj)
private def w179 : Array Nat := #[14094, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 7695, 0, 7866, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 8190, 0, 0, 2025, 0, 1350, 0, 7857, 0, 0, 0, 1350, 0, 1350, 0, 0, 0, 0, 7992, 7128, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 2025, 0, 7128, 0, 0, 0, 0, 8667, 2025, 0, 0, 0, 0, 7965, 0, 7965, 0, 0, 0, 8667, 0, 7965, 0, 8667, 0, 0]
private def z179 : Array Nat := #[14094, 0, 0, 0, 0, 7695, 0, 7938, 0, 0, 0, 7695, 0, 7866, 0, 7695, 0, 0, 0, 7695, 0, 7857, 0, 0, 0, 0, 7713, 0, 0, 7695, 0, 1350, 0, 2025, 0, 0, 0, 7749, 0, 7911, 0, 0, 0, 0, 7992, 2025, 0, 0, 0, 0, 2034, 0, 7992, 0, 0, 1863, 0, 2025, 0, 0, 0, 0, 8667, 6966, 0, 0, 0, 0, 7749, 0, 7965, 0, 0, 0, 8667, 0, 7911, 0, 8667, 0, 0]
private theorem sf179 : (List.range 81).all (fun j => fast (81*179+j) (w179[j]?.getD 0) (z179[j]?.getD 0)) = true := by decide
private theorem s179 : shard 179 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf179) j hj)
private def w180 : Array Nat := #[6561, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 0, 6579, 0, 750, 0, 6579, 0, 0, 0, 6570, 0, 6570, 0, 0, 0, 0, 750, 0, 0, 13851, 0, 6615, 0, 13851, 0, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 13869, 13851, 0, 0, 0, 0, 13860, 0, 13860, 0, 0, 6588, 0, 6588, 0, 0, 0, 0, 7344, 6588, 0, 0, 0, 0, 7353, 0, 6606, 0, 0, 0, 7344, 0, 6597, 0, 7344, 0, 0]
private def z180 : Array Nat := #[6561, 0, 0, 0, 0, 1464, 0, 732, 0, 0, 0, 747, 0, 750, 0, 747, 0, 0, 0, 738, 0, 13131, 0, 0, 0, 0, 6576, 0, 0, 6615, 0, 786, 0, 13851, 0, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 801, 13851, 0, 0, 0, 0, 13860, 0, 801, 0, 0, 6588, 0, 6588, 0, 0, 0, 0, 6594, 6588, 0, 0, 0, 0, 6606, 0, 774, 0, 0, 0, 7344, 0, 777, 0, 13860, 0, 0]
private theorem sf180 : (List.range 81).all (fun j => fast (81*180+j) (w180[j]?.getD 0) (z180[j]?.getD 0)) = true := by decide
private theorem s180 : shard 180 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf180) j hj)
private def w181 : Array Nat := #[0, 0, 13851, 0, 6723, 0, 13851, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 13869, 13851, 0, 0, 0, 0, 13860, 0, 13860, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 7452, 6723, 0, 0, 0, 0, 7461, 0, 7461, 0, 0, 0, 7452, 0, 6732, 0, 7452, 0, 0, 6723, 0, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 6777, 0, 6786, 0, 6777, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 13914]
private def z181 : Array Nat := #[0, 0, 13851, 0, 6723, 0, 13851, 0, 0, 0, 13860, 0, 6723, 0, 0, 0, 0, 13869, 6723, 0, 0, 0, 0, 13860, 0, 900, 0, 0, 891, 0, 6723, 0, 0, 0, 0, 7452, 6615, 0, 0, 0, 0, 7461, 0, 909, 0, 0, 0, 7452, 0, 900, 0, 7452, 0, 0, 1620, 0, 0, 0, 0, 6777, 0, 945, 0, 0, 0, 7506, 0, 207, 0, 6777, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 963]
private theorem sf181 : (List.range 81).all (fun j => fast (81*181+j) (w181[j]?.getD 0) (z181[j]?.getD 0)) = true := by decide
private theorem s181 : shard 181 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf181) j hj)
private def w182 : Array Nat := #[0, 6642, 0, 6642, 0, 0, 0, 0, 7452, 6642, 0, 0, 0, 0, 7461, 0, 7461, 0, 0, 0, 7452, 0, 6651, 0, 7452, 0, 0, 6642, 0, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 6777, 0, 6786, 0, 6777, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 7461, 0, 0, 14013, 0, 6750, 0, 14013, 0, 0, 0, 6750, 0, 6750, 0, 0, 0, 0, 7506, 14013, 0, 0, 0, 0, 7506, 0, 7506, 0]
private def z182 : Array Nat := #[0, 810, 0, 6642, 0, 0, 0, 0, 7452, 6723, 0, 0, 0, 0, 828, 0, 828, 0, 0, 0, 13860, 0, 819, 0, 14022, 0, 0, 810, 0, 0, 0, 0, 6777, 0, 1650, 0, 0, 0, 6777, 0, 153, 0, 6777, 0, 0, 0, 6777, 0, 819, 0, 0, 0, 0, 14022, 0, 0, 8181, 0, 6750, 0, 14013, 0, 0, 0, 6750, 0, 6696, 0, 0, 0, 0, 7506, 8181, 0, 0, 0, 0, 14022, 0, 14022, 0]
private theorem sf182 : (List.range 81).all (fun j => fast (81*182+j) (w182[j]?.getD 0) (z182[j]?.getD 0)) = true := by decide
private theorem s182 : shard 182 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf182) j hj)
private def w183 : Array Nat := #[0, 0, 13851, 0, 7047, 0, 13851, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 13869, 13851, 0, 0, 0, 0, 13860, 0, 13860, 0, 0, 1215, 0, 7047, 0, 0, 0, 0, 7776, 7047, 0, 0, 0, 0, 7785, 0, 7353, 0, 0, 0, 7776, 0, 1224, 0, 7776, 0, 0, 7047, 0, 0, 0, 0, 7101, 0, 1269, 0, 0, 0, 7101, 0, 1278, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 7353]
private def z183 : Array Nat := #[0, 0, 8019, 0, 1215, 0, 13851, 0, 0, 0, 1215, 0, 7047, 0, 0, 0, 0, 1233, 8019, 0, 0, 0, 0, 13860, 0, 13860, 0, 0, 1215, 0, 1215, 0, 0, 0, 0, 7344, 1215, 0, 0, 0, 0, 1233, 0, 1260, 0, 0, 0, 7776, 0, 1251, 0, 13860, 0, 0, 1215, 0, 0, 0, 0, 1269, 0, 1488, 0, 0, 0, 1269, 0, 531, 0, 1269, 0, 0, 0, 1269, 0, 1224, 0, 0, 0, 0, 13914]
private theorem sf183 : (List.range 81).all (fun j => fast (81*183+j) (w183[j]?.getD 0) (z183[j]?.getD 0)) = true := by decide
private theorem s183 : shard 183 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf183) j hj)
private def w184 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 7776, 7047, 0, 0, 0, 0, 7785, 0, 7461, 0, 0, 0, 7776, 0, 1224, 0, 7776, 0, 0, 1296, 0, 0, 0, 0, 7209, 0, 1377, 0, 0, 0, 1377, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 14346, 0, 0, 14337, 0, 7209, 0, 14337, 0, 0, 0, 1377, 0, 7209, 0, 0, 0, 0, 7830, 14337, 0, 0, 0, 0, 7830, 0, 7506, 0]
private def z184 : Array Nat := #[0, 1215, 0, 1296, 0, 0, 0, 0, 7452, 7047, 0, 0, 0, 0, 1233, 0, 7461, 0, 0, 0, 7776, 0, 6732, 0, 13860, 0, 0, 1296, 0, 0, 0, 0, 1377, 0, 1377, 0, 0, 0, 7101, 0, 1386, 0, 1377, 0, 0, 0, 1377, 0, 7209, 0, 0, 0, 0, 7461, 0, 0, 8046, 0, 1377, 0, 14337, 0, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 7506, 14337, 0, 0, 0, 0, 14346, 0, 7506, 0]
private theorem sf184 : (List.range 81).all (fun j => fast (81*184+j) (w184[j]?.getD 0) (z184[j]?.getD 0)) = true := by decide
private theorem s184 : shard 184 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf184) j hj)
private def w185 : Array Nat := #[7047, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7461, 0, 0, 14337, 0, 1296, 0, 14337, 0, 0, 0, 1296, 0, 7128, 0, 0, 0, 0, 7938, 14337, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 1296, 0, 7128, 0, 0, 0, 0, 7938, 1296, 0, 0, 0, 0, 7947, 0, 7947, 0, 0, 0, 7938, 0, 1305, 0, 7938, 0, 0]
private def z185 : Array Nat := #[1215, 0, 0, 0, 0, 7209, 0, 1377, 0, 0, 0, 7938, 0, 1314, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7461, 0, 0, 14256, 0, 1296, 0, 1296, 0, 0, 0, 1269, 0, 1296, 0, 0, 0, 0, 7938, 14337, 0, 0, 0, 0, 7938, 0, 14049, 0, 0, 1377, 0, 1296, 0, 0, 0, 0, 7938, 7074, 0, 0, 0, 0, 7947, 0, 1395, 0, 0, 0, 7938, 0, 1305, 0, 7938, 0, 0]
private theorem sf185 : (List.range 81).all (fun j => fast (81*185+j) (w185[j]?.getD 0) (z185[j]?.getD 0)) = true := by decide
private theorem s185 : shard 185 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf185) j hj)
private def w186 : Array Nat := #[0, 6804, 0, 6804, 0, 0, 0, 0, 7776, 6804, 0, 0, 0, 0, 7785, 0, 7785, 0, 0, 0, 7776, 0, 981, 0, 7776, 0, 0, 6804, 0, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 7101, 0, 7110, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 7785, 0, 0, 8505, 0, 7074, 0, 14337, 0, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 7830, 14337, 0, 0, 0, 0, 7830, 0, 7830, 0]
private def z186 : Array Nat := #[0, 972, 0, 7047, 0, 0, 0, 0, 7776, 6804, 0, 0, 0, 0, 7785, 0, 1233, 0, 0, 0, 7776, 0, 1224, 0, 7776, 0, 0, 972, 0, 0, 0, 0, 7101, 0, 1269, 0, 0, 0, 7830, 0, 1272, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 1287, 0, 0, 13905, 0, 7074, 0, 7074, 0, 0, 0, 1026, 0, 7074, 0, 0, 0, 0, 7830, 8505, 0, 0, 0, 0, 7830, 0, 1251, 0]
private theorem sf186 : (List.range 81).all (fun j => fast (81*186+j) (w186[j]?.getD 0) (z186[j]?.getD 0)) = true := by decide
private theorem s186 : shard 186 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf186) j hj)
private def w187 : Array Nat := #[6804, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7938, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 7785, 0, 0, 14094, 0, 6966, 0, 14094, 0, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 7938, 14094, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 7938, 6966, 0, 0, 0, 0, 7947, 0, 7947, 0, 0, 0, 7938, 0, 6975, 0, 7938, 0, 0]
private def z187 : Array Nat := #[13365, 0, 0, 0, 0, 7938, 0, 1377, 0, 0, 0, 7785, 0, 7218, 0, 7938, 0, 0, 0, 7938, 0, 7209, 0, 0, 0, 0, 14346, 0, 0, 14094, 0, 1134, 0, 14013, 0, 0, 0, 1134, 0, 6966, 0, 0, 0, 0, 7830, 14094, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 1134, 0, 6966, 0, 0, 0, 0, 7803, 6831, 0, 0, 0, 0, 7947, 0, 7947, 0, 0, 0, 7830, 0, 1143, 0, 7938, 0, 0]
private theorem sf187 : (List.range 81).all (fun j => fast (81*187+j) (w187[j]?.getD 0) (z187[j]?.getD 0)) = true := by decide
private theorem s187 : shard 187 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf187) j hj)
private def w188 : Array Nat := #[0, 0, 14337, 0, 7128, 0, 14337, 0, 0, 0, 1296, 0, 7128, 0, 0, 0, 0, 7938, 14337, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 1053, 0, 6885, 0, 0, 0, 0, 7857, 6885, 0, 0, 0, 0, 7866, 0, 7866, 0, 0, 0, 7857, 0, 1062, 0, 7857, 0, 0, 1296, 0, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 7236, 0, 7245, 0, 7236, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 7992]
private def z188 : Array Nat := #[0, 0, 8181, 0, 1296, 0, 14337, 0, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 7938, 14337, 0, 0, 0, 0, 14346, 0, 7938, 0, 0, 1053, 0, 1053, 0, 0, 0, 0, 7938, 1053, 0, 0, 0, 0, 7866, 0, 7974, 0, 0, 0, 7695, 0, 1305, 0, 7857, 0, 0, 6966, 0, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 7020, 0, 7245, 0, 7236, 0, 0, 0, 7236, 0, 7182, 0, 0, 0, 0, 7992]
private theorem sf188 : (List.range 81).all (fun j => fast (81*188+j) (w188[j]?.getD 0) (z188[j]?.getD 0)) = true := by decide
private theorem s188 : shard 188 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf188) j hj)
private def w189 : Array Nat := #[0, 6561, 0, 6561, 0, 0, 0, 0, 6564, 6561, 0, 0, 0, 0, 6579, 0, 4392, 0, 0, 0, 6570, 0, 15318, 0, 15318, 0, 0, 6561, 0, 0, 0, 0, 8802, 0, 6564, 0, 0, 0, 8802, 0, 2259, 0, 8802, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 10944, 0, 0, 6615, 0, 4431, 0, 15363, 0, 0, 0, 15372, 0, 15372, 0, 0, 0, 0, 4446, 6615, 0, 0, 0, 0, 15372, 0, 4437, 0]
private def z189 : Array Nat := #[0, 4374, 0, 15309, 0, 0, 0, 0, 6564, 6561, 0, 0, 0, 0, 4392, 0, 4392, 0, 0, 0, 4383, 0, 4383, 0, 4383, 0, 0, 4374, 0, 0, 0, 0, 6567, 0, 6591, 0, 0, 0, 8802, 0, 4449, 0, 4392, 0, 0, 0, 4383, 0, 4383, 0, 0, 0, 0, 6636, 0, 0, 4428, 0, 4431, 0, 4428, 0, 0, 0, 4437, 0, 2232, 0, 0, 0, 0, 4446, 15363, 0, 0, 0, 0, 4437, 0, 4431, 0]
private theorem sf189 : (List.range 81).all (fun j => fast (81*189+j) (w189[j]?.getD 0) (z189[j]?.getD 0)) = true := by decide
private theorem s189 : shard 189 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf189) j hj)
private def w190 : Array Nat := #[6561, 0, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 8910, 0, 8919, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 10944, 0, 0, 6723, 0, 2403, 0, 6723, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 0, 6741, 6723, 0, 0, 0, 0, 6732, 0, 4545, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 10989, 6723, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 10989, 0, 8964, 0, 10989, 0, 0]
private def z190 : Array Nat := #[15309, 0, 0, 0, 0, 8910, 0, 4377, 0, 0, 0, 10944, 0, 2367, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 10938, 0, 0, 6723, 0, 2403, 0, 4536, 0, 0, 0, 2403, 0, 8964, 0, 0, 0, 0, 4446, 6723, 0, 0, 0, 0, 4545, 0, 4545, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 6591, 6723, 0, 0, 0, 0, 8964, 0, 4419, 0, 0, 0, 10989, 0, 4545, 0, 17505, 0, 0]
private theorem sf190 : (List.range 81).all (fun j => fast (81*190+j) (w190[j]?.getD 0) (z190[j]?.getD 0)) = true := by decide
private theorem s190 : shard 190 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf190) j hj)
private def w191 : Array Nat := #[0, 0, 6723, 0, 6726, 0, 6723, 0, 0, 0, 6732, 0, 8919, 0, 0, 0, 0, 6741, 6723, 0, 0, 0, 0, 6732, 0, 15480, 0, 0, 6642, 0, 6642, 0, 0, 0, 0, 11097, 6642, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 11097, 0, 8964, 0, 11097, 0, 0, 6642, 0, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 8937, 0, 8946, 0, 8937, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 11106]
private def z191 : Array Nat := #[0, 0, 6723, 0, 4539, 0, 15471, 0, 0, 0, 15480, 0, 15480, 0, 0, 0, 0, 4554, 8910, 0, 0, 0, 0, 15480, 0, 4545, 0, 0, 6750, 0, 4455, 0, 0, 0, 0, 11097, 6642, 0, 0, 0, 0, 8964, 0, 4581, 0, 0, 0, 11097, 0, 4464, 0, 11097, 0, 0, 6642, 0, 0, 0, 0, 8937, 0, 6726, 0, 0, 0, 8937, 0, 2313, 0, 8937, 0, 0, 0, 8937, 0, 4464, 0, 0, 0, 0, 11106]
private theorem sf191 : (List.range 81).all (fun j => fast (81*191+j) (w191[j]?.getD 0) (z191[j]?.getD 0)) = true := by decide
private theorem s191 : shard 191 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf191) j hj)
private def w192 : Array Nat := #[6561, 0, 0, 0, 0, 9234, 0, 6564, 0, 0, 0, 9234, 0, 2691, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 10944, 0, 0, 7047, 0, 2727, 0, 4860, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 4878, 7047, 0, 0, 0, 0, 4869, 0, 4869, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 10989, 7047, 0, 0, 0, 0, 9288, 0, 10998, 0, 0, 0, 10989, 0, 4869, 0, 10989, 0, 0]
private def z192 : Array Nat := #[6561, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 0, 10944, 0, 10947, 0, 10944, 0, 0, 0, 4383, 0, 15318, 0, 0, 0, 0, 10944, 0, 0, 6615, 0, 4431, 0, 4860, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 4446, 4860, 0, 0, 0, 0, 4869, 0, 4437, 0, 0, 6588, 0, 4860, 0, 0, 0, 0, 10989, 7047, 0, 0, 0, 0, 10998, 0, 4419, 0, 0, 0, 10989, 0, 4869, 0, 10989, 0, 0]
private theorem sf192 : (List.range 81).all (fun j => fast (81*192+j) (w192[j]?.getD 0) (z192[j]?.getD 0)) = true := by decide
private theorem s192 : shard 192 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf192) j hj)
private def w193 : Array Nat := #[0, 0, 7047, 0, 2835, 0, 15795, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 0, 4878, 7047, 0, 0, 0, 0, 15804, 0, 4869, 0, 0, 4941, 0, 4941, 0, 0, 0, 0, 11421, 7128, 0, 0, 0, 0, 9396, 0, 8964, 0, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 7047, 0, 0, 0, 0, 9396, 0, 8937, 0, 0, 0, 9261, 0, 9405, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 11430]
private def z193 : Array Nat := #[0, 0, 4860, 0, 2835, 0, 4860, 0, 0, 0, 4869, 0, 2835, 0, 0, 0, 0, 4878, 15795, 0, 0, 0, 0, 4869, 0, 4545, 0, 0, 4779, 0, 4941, 0, 0, 0, 0, 10989, 6966, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 11421, 0, 8964, 0, 11097, 0, 0, 4860, 0, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 9261, 0, 8946, 0, 8937, 0, 0, 0, 8937, 0, 9396, 0, 0, 0, 0, 10971]
private theorem sf193 : (List.range 81).all (fun j => fast (81*193+j) (w193[j]?.getD 0) (z193[j]?.getD 0)) = true := by decide
private theorem s193 : shard 193 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf193) j hj)
private def w194 : Array Nat := #[0, 4860, 0, 15795, 0, 0, 0, 0, 11097, 7047, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 11097, 0, 9396, 0, 11097, 0, 0, 4860, 0, 0, 0, 0, 9396, 0, 9423, 0, 0, 0, 9396, 0, 9432, 0, 9396, 0, 0, 0, 9396, 0, 9315, 0, 0, 0, 0, 11025, 0, 0, 7209, 0, 2862, 0, 7209, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 0, 9450, 7209, 0, 0, 0, 0, 9450, 0, 5031, 0]
private def z194 : Array Nat := #[0, 4860, 0, 4860, 0, 0, 0, 0, 11097, 4860, 0, 0, 0, 0, 9396, 0, 11106, 0, 0, 0, 9396, 0, 4464, 0, 17505, 0, 0, 4860, 0, 0, 0, 0, 9423, 0, 4782, 0, 0, 0, 8964, 0, 2880, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 11106, 0, 0, 7209, 0, 2862, 0, 5022, 0, 0, 0, 2862, 0, 9423, 0, 0, 0, 0, 11160, 7209, 0, 0, 0, 0, 5031, 0, 5031, 0]
private theorem sf194 : (List.range 81).all (fun j => fast (81*194+j) (w194[j]?.getD 0) (z194[j]?.getD 0)) = true := by decide
private theorem s194 : shard 194 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf194) j hj)
private def w195 : Array Nat := #[0, 0, 7047, 0, 7050, 0, 7047, 0, 0, 0, 7056, 0, 7056, 0, 0, 0, 0, 7065, 7047, 0, 0, 0, 0, 7056, 0, 4869, 0, 0, 4617, 0, 15552, 0, 0, 0, 0, 11421, 6804, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 11421, 0, 9288, 0, 11421, 0, 0, 6804, 0, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 9261, 0, 9270, 0, 9261, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 11430]
private def z195 : Array Nat := #[0, 0, 7047, 0, 249, 0, 4860, 0, 0, 0, 4869, 0, 15804, 0, 0, 0, 0, 6582, 7047, 0, 0, 0, 0, 4869, 0, 4869, 0, 0, 4617, 0, 4617, 0, 0, 0, 0, 6618, 4617, 0, 0, 0, 0, 9288, 0, 4446, 0, 0, 0, 9288, 0, 4896, 0, 11421, 0, 0, 4617, 0, 0, 0, 0, 9261, 0, 6591, 0, 0, 0, 10998, 0, 2718, 0, 9261, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10992]
private theorem sf195 : (List.range 81).all (fun j => fast (81*195+j) (w195[j]?.getD 0) (z195[j]?.getD 0)) = true := by decide
private theorem s195 : shard 195 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf195) j hj)
private def w196 : Array Nat := #[0, 15552, 0, 15552, 0, 0, 0, 0, 11421, 6804, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 15552, 0, 0, 0, 0, 9153, 0, 9423, 0, 0, 0, 9153, 0, 9405, 0, 9153, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 11430, 0, 0, 7209, 0, 2862, 0, 7209, 0, 0, 0, 2862, 0, 2862, 0, 0, 0, 0, 9450, 7209, 0, 0, 0, 0, 9450, 0, 9450, 0]
private def z196 : Array Nat := #[0, 4617, 0, 4941, 0, 0, 0, 0, 11421, 15552, 0, 0, 0, 0, 11430, 0, 4554, 0, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 4617, 0, 0, 0, 0, 8964, 0, 4620, 0, 0, 0, 9288, 0, 9432, 0, 8964, 0, 0, 0, 8964, 0, 9396, 0, 0, 0, 0, 11106, 0, 0, 7074, 0, 2862, 0, 7209, 0, 0, 0, 2646, 0, 9423, 0, 0, 0, 0, 4905, 7209, 0, 0, 0, 0, 9450, 0, 4896, 0]
private theorem sf196 : (List.range 81).all (fun j => fast (81*196+j) (w196[j]?.getD 0) (z196[j]?.getD 0)) = true := by decide
private theorem s196 : shard 196 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf196) j hj)
private def w197 : Array Nat := #[15552, 0, 0, 0, 0, 9315, 0, 9396, 0, 0, 0, 9153, 0, 9324, 0, 9315, 0, 0, 0, 9315, 0, 9315, 0, 0, 0, 0, 11430, 0, 0, 7128, 0, 2808, 0, 7128, 0, 0, 0, 2808, 0, 2808, 0, 0, 0, 0, 9450, 7128, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 11583, 0, 9423, 0, 11583, 0, 0]
private def z197 : Array Nat := #[4617, 0, 0, 0, 0, 9396, 0, 4620, 0, 0, 0, 9153, 0, 11109, 0, 9396, 0, 0, 0, 9396, 0, 9315, 0, 0, 0, 0, 11106, 0, 0, 4779, 0, 2808, 0, 4779, 0, 0, 0, 2646, 0, 2808, 0, 0, 0, 0, 9450, 7128, 0, 0, 0, 0, 9450, 0, 5058, 0, 0, 4779, 0, 7128, 0, 0, 0, 0, 9423, 6966, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 11583, 0, 0]
private theorem sf197 : (List.range 81).all (fun j => fast (81*197+j) (w197[j]?.getD 0) (z197[j]?.getD 0)) = true := by decide
private theorem s197 : shard 197 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf197) j hj)
private def w198 : Array Nat := #[6561, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 0, 6579, 0, 4395, 0, 4392, 0, 0, 0, 4383, 0, 15318, 0, 0, 0, 0, 6582, 0, 0, 10935, 0, 7344, 0, 10935, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 5850, 10935, 0, 0, 0, 0, 10944, 0, 18234, 0, 0, 8775, 0, 8775, 0, 0, 0, 0, 11718, 8775, 0, 0, 0, 0, 11727, 0, 11727, 0, 0, 0, 11718, 0, 7326, 0, 11718, 0, 0]
private def z198 : Array Nat := #[4374, 0, 0, 0, 0, 6567, 0, 7293, 0, 0, 0, 7308, 0, 5853, 0, 4392, 0, 0, 0, 4383, 0, 4383, 0, 0, 0, 0, 1479, 0, 0, 5832, 0, 16092, 0, 5832, 0, 0, 0, 7344, 0, 16092, 0, 0, 0, 0, 5850, 10935, 0, 0, 0, 0, 5841, 0, 5166, 0, 0, 7317, 0, 16065, 0, 0, 0, 0, 11718, 8775, 0, 0, 0, 0, 11727, 0, 5148, 0, 0, 0, 11718, 0, 16074, 0, 11718, 0, 0]
private theorem sf198 : (List.range 81).all (fun j => fast (81*198+j) (w198[j]?.getD 0) (z198[j]?.getD 0)) = true := by decide
private theorem s198 : shard 198 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf198) j hj)
private def w199 : Array Nat := #[0, 0, 10935, 0, 8910, 0, 10935, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 10953, 10935, 0, 0, 0, 0, 10944, 0, 18234, 0, 0, 7452, 0, 8910, 0, 0, 0, 0, 11826, 8910, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 0, 11826, 0, 9693, 0, 11826, 0, 0, 6723, 0, 0, 0, 0, 8964, 0, 7506, 0, 0, 0, 8964, 0, 7515, 0, 8964, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 11727]
private def z199 : Array Nat := #[0, 0, 10935, 0, 7452, 0, 18225, 0, 0, 0, 7452, 0, 8910, 0, 0, 0, 0, 5850, 10935, 0, 0, 0, 0, 18234, 0, 18234, 0, 0, 7452, 0, 7452, 0, 0, 0, 0, 11718, 7452, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 0, 10368, 0, 9693, 0, 11826, 0, 0, 6723, 0, 0, 0, 0, 7506, 0, 5319, 0, 0, 0, 7506, 0, 16263, 0, 7506, 0, 0, 0, 7506, 0, 9693, 0, 0, 0, 0, 18288]
private theorem sf199 : (List.range 81).all (fun j => fast (81*199+j) (w199[j]?.getD 0) (z199[j]?.getD 0)) = true := by decide
private theorem s199 : shard 199 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf199) j hj)
private def w200 : Array Nat := #[0, 7371, 0, 8829, 0, 0, 0, 0, 11826, 8829, 0, 0, 0, 0, 11835, 0, 11835, 0, 0, 0, 11826, 0, 7380, 0, 11826, 0, 0, 6642, 0, 0, 0, 0, 8964, 0, 7506, 0, 0, 0, 8964, 0, 9702, 0, 8964, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 0, 11106, 0, 0, 11097, 0, 8937, 0, 11097, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 11880, 11097, 0, 0, 0, 0, 11880, 0, 11880, 0]
private def z200 : Array Nat := #[0, 7371, 0, 7371, 0, 0, 0, 0, 11826, 7371, 0, 0, 0, 0, 7389, 0, 11835, 0, 0, 0, 10368, 0, 5193, 0, 18234, 0, 0, 7371, 0, 0, 0, 0, 9693, 0, 16254, 0, 0, 0, 8964, 0, 16263, 0, 9693, 0, 0, 0, 9693, 0, 4464, 0, 0, 0, 0, 11835, 0, 0, 8181, 0, 16227, 0, 11097, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 11880, 11097, 0, 0, 0, 0, 11106, 0, 11880, 0]
private theorem sf200 : (List.range 81).all (fun j => fast (81*200+j) (w200[j]?.getD 0) (z200[j]?.getD 0)) = true := by decide
private theorem s200 : shard 200 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf200) j hj)
private def w201 : Array Nat := #[0, 0, 10935, 0, 7776, 0, 10935, 0, 0, 0, 7776, 0, 9234, 0, 0, 0, 0, 10953, 10935, 0, 0, 0, 0, 10944, 0, 10944, 0, 0, 7776, 0, 7776, 0, 0, 0, 0, 12150, 7776, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 0, 12150, 0, 10017, 0, 12150, 0, 0, 7047, 0, 0, 0, 0, 7830, 0, 5643, 0, 0, 0, 7830, 0, 16587, 0, 7830, 0, 0, 0, 7830, 0, 7830, 0, 0, 0, 0, 10998]
private def z201 : Array Nat := #[0, 0, 8019, 0, 5589, 0, 10935, 0, 0, 0, 7776, 0, 7776, 0, 0, 0, 0, 5850, 10935, 0, 0, 0, 0, 10944, 0, 5841, 0, 0, 7803, 0, 5589, 0, 0, 0, 0, 11718, 7776, 0, 0, 0, 0, 10017, 0, 11727, 0, 0, 0, 10260, 0, 5598, 0, 12150, 0, 0, 7776, 0, 0, 0, 0, 5643, 0, 5643, 0, 0, 0, 7830, 0, 5652, 0, 5643, 0, 0, 0, 5643, 0, 16578, 0, 0, 0, 0, 11727]
private theorem sf201 : (List.range 81).all (fun j => fast (81*201+j) (w201[j]?.getD 0) (z201[j]?.getD 0)) = true := by decide
private theorem s201 : shard 201 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf201) j hj)
private def w202 : Array Nat := #[0, 7776, 0, 7776, 0, 0, 0, 0, 12150, 9234, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 0, 12150, 0, 10125, 0, 12150, 0, 0, 4941, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7938, 0, 3618, 0, 7938, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 12159, 0, 0, 11421, 0, 7938, 0, 11421, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 12204, 11421, 0, 0, 0, 0, 12204, 0, 12204, 0]
private def z202 : Array Nat := #[0, 5589, 0, 16524, 0, 0, 0, 0, 12150, 7776, 0, 0, 0, 0, 12159, 0, 11835, 0, 0, 0, 12150, 0, 10125, 0, 12150, 0, 0, 6399, 0, 0, 0, 0, 7938, 0, 5643, 0, 0, 0, 7830, 0, 3618, 0, 7938, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 6003, 0, 0, 6318, 0, 7938, 0, 6318, 0, 0, 0, 7803, 0, 7938, 0, 0, 0, 0, 12204, 11421, 0, 0, 0, 0, 12204, 0, 11880, 0]
private theorem sf202 : (List.range 81).all (fun j => fast (81*202+j) (w202[j]?.getD 0) (z202[j]?.getD 0)) = true := by decide
private theorem s202 : shard 202 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf202) j hj)
private def w203 : Array Nat := #[4860, 0, 0, 0, 0, 9396, 0, 7938, 0, 0, 0, 9396, 0, 7947, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 11106, 0, 0, 6318, 0, 7857, 0, 18711, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 12312, 11421, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 12312, 7857, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 12312, 0, 10152, 0, 12312, 0, 0]
private def z203 : Array Nat := #[4860, 0, 0, 0, 0, 7938, 0, 5751, 0, 0, 0, 7938, 0, 16695, 0, 7938, 0, 0, 0, 7938, 0, 10125, 0, 0, 0, 0, 11106, 0, 0, 6318, 0, 7965, 0, 5913, 0, 0, 0, 7965, 0, 7857, 0, 0, 0, 0, 10422, 6318, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 7938, 0, 7857, 0, 0, 0, 0, 10395, 7938, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 10854, 0, 10152, 0, 12312, 0, 0]
private theorem sf203 : (List.range 81).all (fun j => fast (81*203+j) (w203[j]?.getD 0) (z203[j]?.getD 0)) = true := by decide
private theorem s203 : shard 203 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf203) j hj)
private def w204 : Array Nat := #[0, 7533, 0, 7533, 0, 0, 0, 0, 12150, 8991, 0, 0, 0, 0, 12159, 0, 12159, 0, 0, 0, 12150, 0, 16290, 0, 12150, 0, 0, 4617, 0, 0, 0, 0, 9288, 0, 7830, 0, 0, 0, 9288, 0, 7839, 0, 9288, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 0, 12159, 0, 0, 8505, 0, 9261, 0, 11421, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 12204, 11421, 0, 0, 0, 0, 12204, 0, 12204, 0]
private def z204 : Array Nat := #[0, 5346, 0, 16281, 0, 0, 0, 0, 8022, 7533, 0, 0, 0, 0, 12159, 0, 12159, 0, 0, 0, 10692, 0, 5355, 0, 12150, 0, 0, 4617, 0, 0, 0, 0, 7830, 0, 5643, 0, 0, 0, 7830, 0, 16587, 0, 7830, 0, 0, 0, 7830, 0, 10017, 0, 0, 0, 0, 6327, 0, 0, 8505, 0, 7803, 0, 6318, 0, 0, 0, 7803, 0, 9261, 0, 0, 0, 0, 12213, 8505, 0, 0, 0, 0, 12204, 0, 12204, 0]
private theorem sf204 : (List.range 81).all (fun j => fast (81*204+j) (w204[j]?.getD 0) (z204[j]?.getD 0)) = true := by decide
private theorem s204 : shard 204 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf204) j hj)
private def w205 : Array Nat := #[15552, 0, 0, 0, 0, 9396, 0, 7938, 0, 0, 0, 7938, 0, 9405, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 11430, 0, 0, 11178, 0, 7695, 0, 18468, 0, 0, 0, 7695, 0, 9153, 0, 0, 0, 0, 10854, 11178, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 7695, 0, 9153, 0, 0, 0, 0, 10854, 9153, 0, 0, 0, 0, 10152, 0, 10152, 0, 0, 0, 10854, 0, 10152, 0, 12312, 0, 0]
private def z205 : Array Nat := #[4617, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 11430, 0, 7947, 0, 7938, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 12159, 0, 0, 6075, 0, 5508, 0, 18468, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 12204, 18468, 0, 0, 0, 0, 10854, 0, 12204, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 12177, 7695, 0, 0, 0, 0, 9936, 0, 12186, 0, 0, 0, 10719, 0, 10152, 0, 10854, 0, 0]
private theorem sf205 : (List.range 81).all (fun j => fast (81*205+j) (w205[j]?.getD 0) (z205[j]?.getD 0)) = true := by decide
private theorem s205 : shard 205 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf205) j hj)
private def w206 : Array Nat := #[0, 0, 11421, 0, 7857, 0, 11421, 0, 0, 0, 7857, 0, 9315, 0, 0, 0, 0, 12312, 11421, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 7614, 0, 7614, 0, 0, 0, 0, 12069, 7614, 0, 0, 0, 0, 10098, 0, 10098, 0, 0, 0, 10773, 0, 10098, 0, 12231, 0, 0, 7128, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 9423, 0, 9432, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 12366]
private def z206 : Array Nat := #[0, 0, 6318, 0, 7857, 0, 6318, 0, 0, 0, 7695, 0, 7857, 0, 0, 0, 0, 10854, 11421, 0, 0, 0, 0, 10854, 0, 12312, 0, 0, 5508, 0, 5427, 0, 0, 0, 0, 12069, 7614, 0, 0, 0, 0, 9936, 0, 10179, 0, 0, 0, 12069, 0, 10098, 0, 12069, 0, 0, 2025, 0, 0, 0, 0, 9423, 0, 7965, 0, 0, 0, 10881, 0, 10161, 0, 9423, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 0, 12366]
private theorem sf206 : (List.range 81).all (fun j => fast (81*206+j) (w206[j]?.getD 0) (z206[j]?.getD 0)) = true := by decide
private theorem s206 : shard 206 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf206) j hj)
private def w207 : Array Nat := #[0, 0, 10935, 0, 10938, 0, 10935, 0, 0, 0, 10944, 0, 10944, 0, 0, 0, 0, 10953, 10935, 0, 0, 0, 0, 10944, 0, 10944, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 7293, 6615, 0, 0, 0, 0, 6633, 0, 4446, 0, 0, 0, 10944, 0, 15372, 0, 10944, 0, 0, 13851, 0, 0, 0, 0, 10989, 0, 10989, 0, 0, 0, 10989, 0, 10998, 0, 10989, 0, 0, 0, 10989, 0, 10989, 0, 0, 0, 0, 10998]
private def z207 : Array Nat := #[0, 0, 7290, 0, 5106, 0, 10935, 0, 0, 0, 10944, 0, 10944, 0, 0, 0, 0, 5121, 10935, 0, 0, 0, 0, 10944, 0, 5112, 0, 0, 4428, 0, 15363, 0, 0, 0, 0, 7293, 6615, 0, 0, 0, 0, 4446, 0, 4446, 0, 0, 0, 13860, 0, 4437, 0, 5112, 0, 0, 13851, 0, 0, 0, 0, 10989, 0, 5157, 0, 0, 0, 7344, 0, 4419, 0, 10989, 0, 0, 0, 10989, 0, 10989, 0, 0, 0, 0, 5166]
private theorem sf207 : (List.range 81).all (fun j => fast (81*207+j) (w207[j]?.getD 0) (z207[j]?.getD 0)) = true := by decide
private theorem s207 : shard 207 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf207) j hj)
private def w208 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 10938, 6723, 0, 0, 0, 0, 6741, 0, 6741, 0, 0, 0, 10944, 0, 6732, 0, 10944, 0, 0, 13932, 0, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 7452, 0, 8964, 0, 11097, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 0, 18234, 0, 0, 7452, 0, 8937, 0, 11097, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 9693, 11097, 0, 0, 0, 0, 9693, 0, 9693, 0]
private def z208 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 7293, 6723, 0, 0, 0, 0, 6741, 0, 909, 0, 0, 0, 10944, 0, 4545, 0, 17505, 0, 0, 13932, 0, 0, 0, 0, 7452, 0, 5265, 0, 0, 0, 7452, 0, 8964, 0, 7452, 0, 0, 0, 7452, 0, 11097, 0, 0, 0, 0, 18234, 0, 0, 7452, 0, 8937, 0, 7452, 0, 0, 0, 3132, 0, 8937, 0, 0, 0, 0, 9693, 10368, 0, 0, 0, 0, 9693, 0, 5274, 0]
private theorem sf208 : (List.range 81).all (fun j => fast (81*208+j) (w208[j]?.getD 0) (z208[j]?.getD 0)) = true := by decide
private theorem s208 : shard 208 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf208) j hj)
private def w209 : Array Nat := #[17496, 0, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 11097, 0, 11106, 0, 11097, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 0, 11106, 0, 0, 7371, 0, 8883, 0, 11016, 0, 0, 0, 8883, 0, 8883, 0, 0, 0, 0, 9693, 11016, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 6750, 0, 6750, 0, 0, 0, 0, 11151, 6750, 0, 0, 0, 0, 11160, 0, 11160, 0, 0, 0, 11151, 0, 6759, 0, 11151, 0, 0]
private def z209 : Array Nat := #[13851, 0, 0, 0, 0, 11097, 0, 11097, 0, 0, 0, 10368, 0, 11106, 0, 11097, 0, 0, 0, 11097, 0, 17505, 0, 0, 0, 0, 11106, 0, 0, 7371, 0, 3051, 0, 5184, 0, 0, 0, 3051, 0, 8883, 0, 0, 0, 0, 9693, 7371, 0, 0, 0, 0, 5193, 0, 5193, 0, 0, 6750, 0, 8937, 0, 0, 0, 0, 11151, 8937, 0, 0, 0, 0, 11160, 0, 4581, 0, 0, 0, 11151, 0, 15507, 0, 11151, 0, 0]
private theorem sf209 : (List.range 81).all (fun j => fast (81*209+j) (w209[j]?.getD 0) (z209[j]?.getD 0)) = true := by decide
private theorem s209 : shard 209 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf209) j hj)
private def w210 : Array Nat := #[0, 7047, 0, 7047, 0, 0, 0, 0, 7293, 7047, 0, 0, 0, 0, 7065, 0, 4878, 0, 0, 0, 10944, 0, 4869, 0, 10944, 0, 0, 17739, 0, 0, 0, 0, 11421, 0, 5589, 0, 0, 0, 7776, 0, 9288, 0, 11421, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 18234, 0, 0, 7776, 0, 9261, 0, 11421, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10017, 11421, 0, 0, 0, 0, 10017, 0, 5598, 0]
private def z210 : Array Nat := #[0, 1215, 0, 4860, 0, 0, 0, 0, 7293, 7047, 0, 0, 0, 0, 1233, 0, 5607, 0, 0, 0, 7299, 0, 4869, 0, 10944, 0, 0, 14094, 0, 0, 0, 0, 5589, 0, 5589, 0, 0, 0, 7776, 0, 3456, 0, 5589, 0, 0, 0, 5589, 0, 11421, 0, 0, 0, 0, 5598, 0, 0, 7776, 0, 3429, 0, 5589, 0, 0, 0, 3429, 0, 9261, 0, 0, 0, 0, 11727, 7776, 0, 0, 0, 0, 5598, 0, 5598, 0]
private theorem sf210 : (List.range 81).all (fun j => fast (81*210+j) (w210[j]?.getD 0) (z210[j]?.getD 0)) = true := by decide
private theorem s210 : shard 210 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf210) j hj)
private def w211 : Array Nat := #[17739, 0, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 11421, 0, 9396, 0, 11421, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 18234, 0, 0, 11421, 0, 3564, 0, 11421, 0, 0, 0, 3564, 0, 9396, 0, 0, 0, 0, 10125, 11421, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11475, 7209, 0, 0, 0, 0, 9450, 0, 3618, 0, 0, 0, 11475, 0, 9450, 0, 11475, 0, 0]
private def z211 : Array Nat := #[17739, 0, 0, 0, 0, 11421, 0, 5589, 0, 0, 0, 7776, 0, 3564, 0, 11421, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 18234, 0, 0, 5589, 0, 3564, 0, 5589, 0, 0, 0, 3456, 0, 3564, 0, 0, 0, 0, 9693, 11421, 0, 0, 0, 0, 10125, 0, 9693, 0, 0, 1377, 0, 7209, 0, 0, 0, 0, 5643, 7938, 0, 0, 0, 0, 3618, 0, 3618, 0, 0, 0, 11475, 0, 3618, 0, 11151, 0, 0]
private theorem sf211 : (List.range 81).all (fun j => fast (81*211+j) (w211[j]?.getD 0) (z211[j]?.getD 0)) = true := by decide
private theorem s211 : shard 211 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf211) j hj)
private def w212 : Array Nat := #[0, 0, 11421, 0, 3483, 0, 11421, 0, 0, 0, 3483, 0, 9315, 0, 0, 0, 0, 10125, 11421, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 1296, 0, 7128, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 11583, 0, 9450, 0, 11583, 0, 0, 14337, 0, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 7938, 0, 9423, 0, 11583, 0, 0, 0, 11583, 0, 11583, 0, 0, 0, 0, 11880]
private def z212 : Array Nat := #[0, 0, 5589, 0, 3483, 0, 5589, 0, 0, 0, 3564, 0, 3483, 0, 0, 0, 0, 10125, 11421, 0, 0, 0, 0, 10125, 0, 5193, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 5751, 1296, 0, 0, 0, 0, 9450, 0, 3618, 0, 0, 0, 7938, 0, 5679, 0, 11583, 0, 0, 14337, 0, 0, 0, 0, 7938, 0, 5751, 0, 0, 0, 7938, 0, 9423, 0, 7938, 0, 0, 0, 7938, 0, 11583, 0, 0, 0, 0, 12564]
private theorem sf212 : (List.range 81).all (fun j => fast (81*212+j) (w212[j]?.getD 0) (z212[j]?.getD 0)) = true := by decide
private theorem s212 : shard 212 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf212) j hj)
private def w213 : Array Nat := #[17496, 0, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 7776, 0, 11430, 0, 11421, 0, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 11430, 0, 0, 11178, 0, 3213, 0, 11178, 0, 0, 0, 9045, 0, 9045, 0, 0, 0, 0, 10017, 11178, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 11475, 7074, 0, 0, 0, 0, 11484, 0, 11484, 0, 0, 0, 11475, 0, 7083, 0, 11475, 0, 0]
private def z213 : Array Nat := #[16767, 0, 0, 0, 0, 7776, 0, 5589, 0, 0, 0, 7776, 0, 11430, 0, 7776, 0, 0, 0, 7776, 0, 11421, 0, 0, 0, 0, 5598, 0, 0, 5346, 0, 3456, 0, 5346, 0, 0, 0, 3213, 0, 9288, 0, 0, 0, 0, 10017, 11178, 0, 0, 0, 0, 10017, 0, 5598, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 5643, 7074, 0, 0, 0, 0, 11484, 0, 5652, 0, 0, 0, 7830, 0, 4896, 0, 11475, 0, 0]
private theorem sf213 : (List.range 81).all (fun j => fast (81*213+j) (w213[j]?.getD 0) (z213[j]?.getD 0)) = true := by decide
private theorem s213 : shard 213 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf213) j hj)
private def w214 : Array Nat := #[0, 0, 11178, 0, 9153, 0, 11178, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 10125, 11178, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 7938, 6966, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 0, 7938, 0, 9450, 0, 11583, 0, 0, 17739, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7938, 0, 9423, 0, 7938, 0, 0, 0, 7938, 0, 11583, 0, 0, 0, 0, 12204]
private def z214 : Array Nat := #[0, 0, 11178, 0, 3321, 0, 11421, 0, 0, 0, 3321, 0, 9153, 0, 0, 0, 0, 12159, 11178, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 1134, 0, 4779, 0, 0, 0, 0, 7938, 6966, 0, 0, 0, 0, 10179, 0, 3618, 0, 0, 0, 7938, 0, 9450, 0, 7938, 0, 0, 14094, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 10719, 0, 3375, 0, 7938, 0, 0, 0, 7938, 0, 10854, 0, 0, 0, 0, 12204]
private theorem sf214 : (List.range 81).all (fun j => fast (81*214+j) (w214[j]?.getD 0) (z214[j]?.getD 0)) = true := by decide
private theorem s214 : shard 214 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf214) j hj)
private def w215 : Array Nat := #[0, 7128, 0, 7128, 0, 0, 0, 0, 11583, 7128, 0, 0, 0, 0, 11592, 0, 11592, 0, 0, 0, 11583, 0, 7137, 0, 11583, 0, 0, 17739, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 7857, 0, 9369, 0, 7857, 0, 0, 0, 7857, 0, 11502, 0, 0, 0, 0, 12312, 0, 0, 7857, 0, 9342, 0, 7857, 0, 0, 0, 3510, 0, 9342, 0, 0, 0, 0, 10152, 7857, 0, 0, 0, 0, 10152, 0, 10152, 0]
private def z215 : Array Nat := #[0, 1296, 0, 7128, 0, 0, 0, 0, 7938, 7857, 0, 0, 0, 0, 11592, 0, 11592, 0, 0, 0, 10125, 0, 1305, 0, 11583, 0, 0, 13932, 0, 0, 0, 0, 7857, 0, 5508, 0, 0, 0, 7695, 0, 3537, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 12312, 0, 0, 7695, 0, 3510, 0, 7857, 0, 0, 0, 9180, 0, 9180, 0, 0, 0, 0, 10152, 7857, 0, 0, 0, 0, 10098, 0, 10152, 0]
private theorem sf215 : (List.range 81).all (fun j => fast (81*215+j) (w215[j]?.getD 0) (z215[j]?.getD 0)) = true := by decide
private theorem s215 : shard 215 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf215) j hj)
private def w216 : Array Nat := #[6561, 0, 0, 0, 0, 6567, 0, 6564, 0, 0, 0, 6579, 0, 2208, 0, 13140, 0, 0, 0, 13131, 0, 13131, 0, 0, 0, 0, 6582, 0, 0, 10935, 0, 2241, 0, 15309, 0, 0, 0, 6615, 0, 6615, 0, 0, 0, 0, 10953, 15309, 0, 0, 0, 0, 15318, 0, 2250, 0, 0, 6588, 0, 6588, 0, 0, 0, 0, 8802, 6588, 0, 0, 0, 0, 8811, 0, 2232, 0, 0, 0, 8802, 0, 2223, 0, 8802, 0, 0]
private def z216 : Array Nat := #[13122, 0, 0, 0, 0, 6567, 0, 4377, 0, 0, 0, 4392, 0, 4395, 0, 2205, 0, 0, 0, 2196, 0, 2196, 0, 0, 0, 0, 13137, 0, 0, 10935, 0, 2241, 0, 2241, 0, 0, 0, 2241, 0, 15318, 0, 0, 0, 0, 2259, 10935, 0, 0, 0, 0, 2250, 0, 2259, 0, 0, 2214, 0, 2241, 0, 0, 0, 0, 10992, 6588, 0, 0, 0, 0, 2232, 0, 2232, 0, 0, 0, 8802, 0, 2223, 0, 2232, 0, 0]
private theorem sf216 : (List.range 81).all (fun j => fast (81*216+j) (w216[j]?.getD 0) (z216[j]?.getD 0)) = true := by decide
private theorem s216 : shard 216 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf216) j hj)
private def w217 : Array Nat := #[0, 0, 15309, 0, 6723, 0, 15309, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 15327, 15309, 0, 0, 0, 0, 15318, 0, 15318, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 8910, 6723, 0, 0, 0, 0, 8919, 0, 8919, 0, 0, 0, 8910, 0, 2358, 0, 8910, 0, 0, 6723, 0, 0, 0, 0, 6777, 0, 2403, 0, 0, 0, 6777, 0, 2412, 0, 6777, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 15372]
private def z217 : Array Nat := #[0, 0, 10935, 0, 2349, 0, 15309, 0, 0, 0, 6723, 0, 6723, 0, 0, 0, 0, 10938, 15309, 0, 0, 0, 0, 15318, 0, 2358, 0, 0, 6750, 0, 2349, 0, 0, 0, 0, 10938, 6723, 0, 0, 0, 0, 8919, 0, 2421, 0, 0, 0, 8802, 0, 2358, 0, 8910, 0, 0, 6723, 0, 0, 0, 0, 2403, 0, 2403, 0, 0, 0, 6777, 0, 2412, 0, 2403, 0, 0, 0, 2403, 0, 8964, 0, 0, 0, 0, 8805]
private theorem sf217 : (List.range 81).all (fun j => fast (81*217+j) (w217[j]?.getD 0) (z217[j]?.getD 0)) = true := by decide
private theorem s217 : shard 217 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf217) j hj)
private def w218 : Array Nat := #[0, 6642, 0, 6642, 0, 0, 0, 0, 8910, 6642, 0, 0, 0, 0, 8919, 0, 8919, 0, 0, 0, 8910, 0, 2277, 0, 8910, 0, 0, 6642, 0, 0, 0, 0, 6777, 0, 2403, 0, 0, 0, 6777, 0, 2412, 0, 6777, 0, 0, 0, 6777, 0, 8964, 0, 0, 0, 0, 8919, 0, 0, 11097, 0, 6750, 0, 15471, 0, 0, 0, 6750, 0, 6750, 0, 0, 0, 0, 8964, 15471, 0, 0, 0, 0, 8964, 0, 8964, 0]
private def z218 : Array Nat := #[0, 2349, 0, 2268, 0, 0, 0, 0, 8910, 6642, 0, 0, 0, 0, 8919, 0, 2367, 0, 0, 0, 8910, 0, 2277, 0, 8910, 0, 0, 4455, 0, 0, 0, 0, 8964, 0, 2403, 0, 0, 0, 6777, 0, 2340, 0, 8964, 0, 0, 0, 8964, 0, 2277, 0, 0, 0, 0, 2421, 0, 0, 11097, 0, 2322, 0, 11097, 0, 0, 0, 6750, 0, 2322, 0, 0, 0, 0, 8964, 15363, 0, 0, 0, 0, 8964, 0, 2385, 0]
private theorem sf218 : (List.range 81).all (fun j => fast (81*218+j) (w218[j]?.getD 0) (z218[j]?.getD 0)) = true := by decide
private theorem s218 : shard 218 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf218) j hj)
private def w219 : Array Nat := #[0, 0, 10935, 0, 2673, 0, 15309, 0, 0, 0, 7047, 0, 7047, 0, 0, 0, 0, 10953, 15309, 0, 0, 0, 0, 15318, 0, 15318, 0, 0, 2673, 0, 2673, 0, 0, 0, 0, 8802, 7047, 0, 0, 0, 0, 9243, 0, 8811, 0, 0, 0, 9234, 0, 2682, 0, 9234, 0, 0, 7047, 0, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 7101, 0, 2736, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 8811]
private def z219 : Array Nat := #[0, 0, 10935, 0, 2673, 0, 10935, 0, 0, 0, 10944, 0, 2673, 0, 0, 0, 0, 10953, 2673, 0, 0, 0, 0, 10944, 0, 10938, 0, 0, 2241, 0, 2673, 0, 0, 0, 0, 8802, 7074, 0, 0, 0, 0, 8811, 0, 2259, 0, 0, 0, 8802, 0, 2709, 0, 8802, 0, 0, 4860, 0, 0, 0, 0, 2727, 0, 6591, 0, 0, 0, 8811, 0, 2718, 0, 2727, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 0, 10992]
private theorem sf219 : (List.range 81).all (fun j => fast (81*219+j) (w219[j]?.getD 0) (z219[j]?.getD 0)) = true := by decide
private theorem s219 : shard 219 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf219) j hj)
private def w220 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 9234, 7047, 0, 0, 0, 0, 9243, 0, 8919, 0, 0, 0, 9234, 0, 2682, 0, 9234, 0, 0, 2754, 0, 0, 0, 0, 7209, 0, 2835, 0, 0, 0, 7209, 0, 2844, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 8919, 0, 0, 11421, 0, 7209, 0, 15795, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 9288, 15795, 0, 0, 0, 0, 9288, 0, 8964, 0]
private def z220 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 10938, 2673, 0, 0, 0, 0, 8919, 0, 8919, 0, 0, 0, 9234, 0, 2358, 0, 8910, 0, 0, 4941, 0, 0, 0, 0, 2727, 0, 2403, 0, 0, 0, 2727, 0, 2844, 0, 2727, 0, 0, 0, 2727, 0, 2835, 0, 0, 0, 0, 11106, 0, 0, 11421, 0, 2700, 0, 11097, 0, 0, 0, 2700, 0, 7209, 0, 0, 0, 0, 8973, 11421, 0, 0, 0, 0, 8964, 0, 8964, 0]
private theorem sf220 : (List.range 81).all (fun j => fast (81*220+j) (w220[j]?.getD 0) (z220[j]?.getD 0)) = true := by decide
private theorem s220 : shard 220 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf220) j hj)
private def w221 : Array Nat := #[13608, 0, 0, 0, 0, 7209, 0, 2835, 0, 0, 0, 7209, 0, 2844, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 8919, 0, 0, 11421, 0, 2754, 0, 11016, 0, 0, 0, 7236, 0, 7128, 0, 0, 0, 0, 9396, 15795, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 7209, 0, 7128, 0, 0, 0, 0, 9396, 7128, 0, 0, 0, 0, 9405, 0, 9405, 0, 0, 0, 9396, 0, 2763, 0, 9396, 0, 0]
private def z221 : Array Nat := #[2673, 0, 0, 0, 0, 2835, 0, 2835, 0, 0, 0, 7209, 0, 2844, 0, 2835, 0, 0, 0, 2835, 0, 9396, 0, 0, 0, 0, 8919, 0, 0, 11340, 0, 2862, 0, 11016, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 8964, 11016, 0, 0, 0, 0, 9396, 0, 8964, 0, 0, 2700, 0, 2835, 0, 0, 0, 0, 8937, 7209, 0, 0, 0, 0, 9405, 0, 8946, 0, 0, 0, 8964, 0, 2844, 0, 9396, 0, 0]
private theorem sf221 : (List.range 81).all (fun j => fast (81*221+j) (w221[j]?.getD 0) (z221[j]?.getD 0)) = true := by decide
private theorem s221 : shard 221 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf221) j hj)
private def w222 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 9234, 6804, 0, 0, 0, 0, 9243, 0, 9243, 0, 0, 0, 9234, 0, 2439, 0, 9234, 0, 0, 13365, 0, 0, 0, 0, 7101, 0, 2727, 0, 0, 0, 7101, 0, 2736, 0, 7101, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 11430, 0, 0, 11421, 0, 7074, 0, 11421, 0, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 9288, 11421, 0, 0, 0, 0, 9288, 0, 9288, 0]
private def z222 : Array Nat := #[0, 2430, 0, 2430, 0, 0, 0, 0, 10938, 2430, 0, 0, 0, 0, 9243, 0, 10947, 0, 0, 0, 10944, 0, 2682, 0, 9234, 0, 0, 2430, 0, 0, 0, 0, 2727, 0, 2727, 0, 0, 0, 7101, 0, 2736, 0, 2727, 0, 0, 0, 2727, 0, 9288, 0, 0, 0, 0, 10947, 0, 0, 7074, 0, 2700, 0, 11421, 0, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 10992, 11421, 0, 0, 0, 0, 9288, 0, 2709, 0]
private theorem sf222 : (List.range 81).all (fun j => fast (81*222+j) (w222[j]?.getD 0) (z222[j]?.getD 0)) = true := by decide
private theorem s222 : shard 222 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf222) j hj)
private def w223 : Array Nat := #[13365, 0, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 7209, 0, 7218, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 9243, 0, 0, 15552, 0, 2592, 0, 15552, 0, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 9288, 15552, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 6966, 0, 6966, 0, 0, 0, 0, 9261, 6966, 0, 0, 0, 0, 9405, 0, 9405, 0, 0, 0, 9261, 0, 2601, 0, 9396, 0, 0]
private def z223 : Array Nat := #[2430, 0, 0, 0, 0, 7209, 0, 2433, 0, 0, 0, 9243, 0, 2844, 0, 7209, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11424, 0, 0, 11097, 0, 2592, 0, 11097, 0, 0, 0, 2484, 0, 2592, 0, 0, 0, 0, 9288, 15552, 0, 0, 0, 0, 9288, 0, 2412, 0, 0, 2457, 0, 2592, 0, 0, 0, 0, 9261, 6966, 0, 0, 0, 0, 9270, 0, 2718, 0, 0, 0, 9261, 0, 2601, 0, 9261, 0, 0]
private theorem sf223 : (List.range 81).all (fun j => fast (81*223+j) (w223[j]?.getD 0) (z223[j]?.getD 0)) = true := by decide
private theorem s223 : shard 223 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf223) j hj)
private def w224 : Array Nat := #[0, 0, 11421, 0, 7128, 0, 15795, 0, 0, 0, 7128, 0, 7128, 0, 0, 0, 0, 9396, 15795, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 2511, 0, 2511, 0, 0, 0, 0, 9153, 6885, 0, 0, 0, 0, 9324, 0, 9405, 0, 0, 0, 9153, 0, 2520, 0, 9315, 0, 0, 7128, 0, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 7236, 0, 7245, 0, 7236, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 9450]
private def z224 : Array Nat := #[0, 0, 11421, 0, 2592, 0, 15471, 0, 0, 0, 2592, 0, 7128, 0, 0, 0, 0, 9405, 11421, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 2592, 0, 2511, 0, 0, 0, 0, 8964, 2592, 0, 0, 0, 0, 9405, 0, 9432, 0, 0, 0, 9153, 0, 2628, 0, 9396, 0, 0, 13527, 0, 0, 0, 0, 7236, 0, 2862, 0, 0, 0, 7236, 0, 9432, 0, 7236, 0, 0, 0, 7236, 0, 2808, 0, 0, 0, 0, 9450]
private theorem sf224 : (List.range 81).all (fun j => fast (81*224+j) (w224[j]?.getD 0) (z224[j]?.getD 0)) = true := by decide
private theorem s224 : shard 224 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf224) j hj)
private def w225 : Array Nat := #[0, 0, 8748, 0, 11667, 0, 8748, 0, 0, 0, 8757, 0, 8757, 0, 0, 0, 0, 11682, 8748, 0, 0, 0, 0, 8757, 0, 16047, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 10938, 6615, 0, 0, 0, 0, 2259, 0, 2259, 0, 0, 0, 10944, 0, 2250, 0, 16047, 0, 0, 10935, 0, 0, 0, 0, 8802, 0, 16092, 0, 0, 0, 8802, 0, 16101, 0, 8802, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 16101]
private def z225 : Array Nat := #[0, 0, 11664, 0, 11667, 0, 11664, 0, 0, 0, 11673, 0, 16047, 0, 0, 0, 0, 11682, 8748, 0, 0, 0, 0, 11673, 0, 11667, 0, 0, 2241, 0, 2241, 0, 0, 0, 0, 5835, 2241, 0, 0, 0, 0, 2259, 0, 2988, 0, 0, 0, 11673, 0, 2979, 0, 18234, 0, 0, 10935, 0, 0, 0, 0, 11718, 0, 5835, 0, 0, 0, 11718, 0, 16101, 0, 11718, 0, 0, 0, 11718, 0, 16092, 0, 0, 0, 0, 11736]
private theorem sf225 : (List.range 81).all (fun j => fast (81*225+j) (w225[j]?.getD 0) (z225[j]?.getD 0)) = true := by decide
private theorem s225 : shard 225 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf225) j hj)
private def w226 : Array Nat := #[0, 6723, 0, 6723, 0, 0, 0, 0, 8751, 6723, 0, 0, 0, 0, 6741, 0, 2367, 0, 0, 0, 8757, 0, 2358, 0, 15318, 0, 0, 11016, 0, 0, 0, 0, 8910, 0, 11826, 0, 0, 0, 11826, 0, 7506, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 16776, 0, 0, 11826, 0, 7479, 0, 8910, 0, 0, 0, 7479, 0, 7479, 0, 0, 0, 0, 9693, 8910, 0, 0, 0, 0, 9693, 0, 9693, 0]
private def z226 : Array Nat := #[0, 7452, 0, 2349, 0, 0, 0, 0, 10938, 6723, 0, 0, 0, 0, 7470, 0, 5283, 0, 0, 0, 11673, 0, 2358, 0, 16047, 0, 0, 5913, 0, 0, 0, 0, 11826, 0, 11826, 0, 0, 0, 8181, 0, 7506, 0, 11826, 0, 0, 0, 11826, 0, 8910, 0, 0, 0, 0, 11835, 0, 0, 8181, 0, 7479, 0, 11826, 0, 0, 0, 7479, 0, 7506, 0, 0, 0, 0, 11709, 8181, 0, 0, 0, 0, 9693, 0, 9693, 0]
private theorem sf226 : (List.range 81).all (fun j => fast (81*226+j) (w226[j]?.getD 0) (z226[j]?.getD 0)) = true := by decide
private theorem s226 : shard 226 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf226) j hj)
private def w227 : Array Nat := #[15309, 0, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 8910, 0, 8919, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 8919, 0, 0, 11745, 0, 7425, 0, 11745, 0, 0, 0, 7425, 0, 7425, 0, 0, 0, 0, 9693, 8829, 0, 0, 0, 0, 9693, 0, 9693, 0, 0, 6750, 0, 6750, 0, 0, 0, 0, 8964, 6750, 0, 0, 0, 0, 8973, 0, 9702, 0, 0, 0, 8964, 0, 2385, 0, 8964, 0, 0]
private def z227 : Array Nat := #[18225, 0, 0, 0, 0, 8910, 0, 11826, 0, 0, 0, 8181, 0, 16209, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 11835, 0, 0, 11826, 0, 3051, 0, 11745, 0, 0, 0, 7425, 0, 7425, 0, 0, 0, 0, 9693, 11745, 0, 0, 0, 0, 11754, 0, 9693, 0, 0, 2376, 0, 8937, 0, 0, 0, 0, 9693, 6750, 0, 0, 0, 0, 9702, 0, 16263, 0, 0, 0, 8964, 0, 2385, 0, 9693, 0, 0]
private theorem sf227 : (List.range 81).all (fun j => fast (81*227+j) (w227[j]?.getD 0) (z227[j]?.getD 0)) = true := by decide
private theorem s227 : shard 227 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf227) j hj)
private def w228 : Array Nat := #[0, 2673, 0, 2673, 0, 0, 0, 0, 10938, 7047, 0, 0, 0, 0, 2691, 0, 3420, 0, 0, 0, 8757, 0, 2682, 0, 8757, 0, 0, 15552, 0, 0, 0, 0, 12150, 0, 12150, 0, 0, 0, 12150, 0, 7830, 0, 12150, 0, 0, 0, 12150, 0, 9234, 0, 0, 0, 0, 16776, 0, 0, 12150, 0, 7803, 0, 12150, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 0, 10017, 9234, 0, 0, 0, 0, 10017, 0, 10017, 0]
private def z228 : Array Nat := #[0, 5589, 0, 2673, 0, 0, 0, 0, 8022, 7776, 0, 0, 0, 0, 5607, 0, 5607, 0, 0, 0, 10944, 0, 3411, 0, 11673, 0, 0, 18468, 0, 0, 0, 0, 12150, 0, 11718, 0, 0, 0, 8073, 0, 3456, 0, 12150, 0, 0, 0, 12150, 0, 12150, 0, 0, 0, 0, 11727, 0, 0, 8046, 0, 3429, 0, 12150, 0, 0, 0, 7803, 0, 7803, 0, 0, 0, 0, 11709, 12150, 0, 0, 0, 0, 10017, 0, 11700, 0]
private theorem sf228 : (List.range 81).all (fun j => fast (81*228+j) (w228[j]?.getD 0) (z228[j]?.getD 0)) = true := by decide
private theorem s228 : shard 228 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf228) j hj)
private def w229 : Array Nat := #[15552, 0, 0, 0, 0, 9234, 0, 16524, 0, 0, 0, 9234, 0, 7938, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 16776, 0, 0, 12150, 0, 7938, 0, 16524, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 10017, 9234, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 7938, 0, 7209, 0, 0, 0, 0, 10017, 7209, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 9288, 0, 7992, 0, 10017, 0, 0]
private def z229 : Array Nat := #[15552, 0, 0, 0, 0, 12150, 0, 11826, 0, 0, 0, 12150, 0, 7938, 0, 12150, 0, 0, 0, 12150, 0, 16524, 0, 0, 0, 0, 16776, 0, 0, 12150, 0, 7965, 0, 11826, 0, 0, 0, 3456, 0, 7938, 0, 0, 0, 0, 10017, 12150, 0, 0, 0, 0, 10017, 0, 9693, 0, 0, 2106, 0, 7938, 0, 0, 0, 0, 11880, 2106, 0, 0, 0, 0, 7992, 0, 9702, 0, 0, 0, 10017, 0, 3618, 0, 16578, 0, 0]
private theorem sf229 : (List.range 81).all (fun j => fast (81*229+j) (w229[j]?.getD 0) (z229[j]?.getD 0)) = true := by decide
private theorem s229 : shard 229 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf229) j hj)
private def w230 : Array Nat := #[0, 0, 12150, 0, 7857, 0, 16524, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 10125, 9234, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 5670, 0, 2754, 0, 0, 0, 0, 10125, 7857, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 9396, 0, 7992, 0, 9396, 0, 0, 11421, 0, 0, 0, 0, 9396, 0, 12312, 0, 0, 0, 12312, 0, 7965, 0, 9396, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 0, 10422]
private def z230 : Array Nat := #[0, 0, 12150, 0, 3564, 0, 11745, 0, 0, 0, 7938, 0, 7857, 0, 0, 0, 0, 10377, 12150, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 7965, 0, 5670, 0, 0, 0, 0, 12312, 2025, 0, 0, 0, 0, 7992, 0, 3618, 0, 0, 0, 12312, 0, 10179, 0, 10125, 0, 0, 6318, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 8667, 0, 7965, 0, 12312, 0, 0, 0, 12312, 0, 9396, 0, 0, 0, 0, 10422]
private theorem sf230 : (List.range 81).all (fun j => fast (81*230+j) (w230[j]?.getD 0) (z230[j]?.getD 0)) = true := by decide
private theorem s230 : shard 230 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf230) j hj)
private def w231 : Array Nat := #[15309, 0, 0, 0, 0, 9234, 0, 12150, 0, 0, 0, 12150, 0, 9243, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 12159, 0, 0, 11907, 0, 3213, 0, 16281, 0, 0, 0, 7587, 0, 7587, 0, 0, 0, 0, 10017, 8991, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 7074, 0, 7074, 0, 0, 0, 0, 10017, 7074, 0, 0, 0, 0, 9297, 0, 10026, 0, 0, 0, 9288, 0, 2709, 0, 9288, 0, 0]
private def z231 : Array Nat := #[10935, 0, 0, 0, 0, 12150, 0, 12150, 0, 0, 0, 8505, 0, 12159, 0, 12150, 0, 0, 0, 12150, 0, 9234, 0, 0, 0, 0, 12159, 0, 0, 11907, 0, 3213, 0, 12150, 0, 0, 0, 3213, 0, 7830, 0, 0, 0, 0, 11736, 11907, 0, 0, 0, 0, 10017, 0, 10017, 0, 0, 7803, 0, 2700, 0, 0, 0, 0, 12204, 7074, 0, 0, 0, 0, 10026, 0, 5634, 0, 0, 0, 12204, 0, 2709, 0, 10017, 0, 0]
private theorem sf231 : (List.range 81).all (fun j => fast (81*231+j) (w231[j]?.getD 0) (z231[j]?.getD 0)) = true := by decide
private theorem s231 : shard 231 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf231) j hj)
private def w232 : Array Nat := #[0, 0, 8991, 0, 7695, 0, 16281, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 10701, 8991, 0, 0, 0, 0, 10125, 0, 10125, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 12312, 6966, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 12312, 0, 7992, 0, 9396, 0, 0, 15552, 0, 0, 0, 0, 12312, 0, 12312, 0, 0, 0, 8667, 0, 7965, 0, 12312, 0, 0, 0, 12312, 0, 9396, 0, 0, 0, 0, 10746]
private def z232 : Array Nat := #[0, 0, 11907, 0, 3321, 0, 16281, 0, 0, 0, 7695, 0, 7695, 0, 0, 0, 0, 12168, 16281, 0, 0, 0, 0, 16290, 0, 11835, 0, 0, 5508, 0, 2592, 0, 0, 0, 0, 10017, 7695, 0, 0, 0, 0, 7992, 0, 7992, 0, 0, 0, 8667, 0, 7992, 0, 12312, 0, 0, 18468, 0, 0, 0, 0, 8667, 0, 12177, 0, 0, 0, 8532, 0, 7965, 0, 8667, 0, 0, 0, 8667, 0, 8667, 0, 0, 0, 0, 12186]
private theorem sf232 : (List.range 81).all (fun j => fast (81*232+j) (w232[j]?.getD 0) (z232[j]?.getD 0)) = true := by decide
private theorem s232 : shard 232 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf232) j hj)
private def w233 : Array Nat := #[0, 7857, 0, 7128, 0, 0, 0, 0, 9396, 7128, 0, 0, 0, 0, 9405, 0, 9405, 0, 0, 0, 9396, 0, 2763, 0, 9396, 0, 0, 18468, 0, 0, 0, 0, 12231, 0, 12231, 0, 0, 0, 8586, 0, 7911, 0, 12231, 0, 0, 0, 12231, 0, 9315, 0, 0, 0, 0, 10854, 0, 0, 8586, 0, 7884, 0, 12231, 0, 0, 0, 7884, 0, 7884, 0, 0, 0, 0, 10152, 12231, 0, 0, 0, 0, 10152, 0, 10152, 0]
private def z233 : Array Nat := #[0, 2025, 0, 7857, 0, 0, 0, 0, 12312, 2025, 0, 0, 0, 0, 9405, 0, 10134, 0, 0, 0, 8667, 0, 5679, 0, 9396, 0, 0, 18468, 0, 0, 0, 0, 12069, 0, 12339, 0, 0, 0, 12069, 0, 7911, 0, 12069, 0, 0, 0, 12069, 0, 12231, 0, 0, 0, 0, 10854, 0, 0, 12069, 0, 7884, 0, 12069, 0, 0, 0, 7722, 0, 7884, 0, 0, 0, 0, 9936, 8586, 0, 0, 0, 0, 9936, 0, 10152, 0]
private theorem sf233 : (List.range 81).all (fun j => fast (81*233+j) (w233[j]?.getD 0) (z233[j]?.getD 0)) = true := by decide
private theorem s233 : shard 233 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf233) j hj)
private def w234 : Array Nat := #[0, 10935, 0, 15309, 0, 0, 0, 0, 10938, 10935, 0, 0, 0, 0, 10953, 0, 10953, 0, 0, 0, 10944, 0, 15318, 0, 15318, 0, 0, 10935, 0, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 8802, 0, 8811, 0, 8802, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 16047, 0, 0, 8802, 0, 10992, 0, 8802, 0, 0, 0, 8811, 0, 8811, 0, 0, 0, 0, 11007, 8802, 0, 0, 0, 0, 8811, 0, 2979, 0]
private def z234 : Array Nat := #[0, 10935, 0, 10935, 0, 0, 0, 0, 10941, 10935, 0, 0, 0, 0, 10953, 0, 5121, 0, 0, 0, 10944, 0, 5115, 0, 10953, 0, 0, 10935, 0, 0, 0, 0, 8802, 0, 2970, 0, 0, 0, 7344, 0, 2259, 0, 8802, 0, 0, 0, 8802, 0, 8802, 0, 0, 0, 0, 2988, 0, 0, 10989, 0, 2973, 0, 2970, 0, 0, 0, 2979, 0, 15372, 0, 0, 0, 0, 2988, 8802, 0, 0, 0, 0, 2979, 0, 10992, 0]
private theorem sf234 : (List.range 81).all (fun j => fast (81*234+j) (w234[j]?.getD 0) (z234[j]?.getD 0)) = true := by decide
private theorem s234 : shard 234 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf234) j hj)
private def w235 : Array Nat := #[15309, 0, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 7452, 0, 8919, 0, 8910, 0, 0, 0, 8910, 0, 8910, 0, 0, 0, 0, 16047, 0, 0, 11097, 0, 6777, 0, 8910, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 11115, 8910, 0, 0, 0, 0, 8919, 0, 11106, 0, 0, 11097, 0, 11097, 0, 0, 0, 0, 16092, 11097, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 16092, 0, 8964, 0, 16092, 0, 0]
private def z235 : Array Nat := #[10935, 0, 0, 0, 0, 7452, 0, 3078, 0, 0, 0, 7452, 0, 8919, 0, 7452, 0, 0, 0, 7452, 0, 8910, 0, 0, 0, 0, 16047, 0, 0, 7452, 0, 2403, 0, 11097, 0, 0, 0, 6777, 0, 6777, 0, 0, 0, 0, 5283, 11097, 0, 0, 0, 0, 11106, 0, 3087, 0, 0, 10962, 0, 11097, 0, 0, 0, 0, 16092, 8181, 0, 0, 0, 0, 7506, 0, 3132, 0, 0, 0, 16092, 0, 8964, 0, 16092, 0, 0]
private theorem sf235 : (List.range 81).all (fun j => fast (81*235+j) (w235[j]?.getD 0) (z235[j]?.getD 0)) = true := by decide
private theorem s235 : shard 235 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf235) j hj)
private def w236 : Array Nat := #[0, 0, 8910, 0, 8913, 0, 8910, 0, 0, 0, 8919, 0, 8919, 0, 0, 0, 0, 8928, 8910, 0, 0, 0, 0, 8919, 0, 8919, 0, 0, 11016, 0, 11016, 0, 0, 0, 0, 16200, 11016, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 16200, 0, 8964, 0, 16200, 0, 0, 11016, 0, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 8937, 0, 8946, 0, 8937, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 0, 9693]
private def z236 : Array Nat := #[0, 0, 11097, 0, 11100, 0, 8910, 0, 0, 0, 8919, 0, 8919, 0, 0, 0, 0, 11115, 8910, 0, 0, 0, 0, 8919, 0, 3087, 0, 0, 5184, 0, 11016, 0, 0, 0, 0, 11826, 8208, 0, 0, 0, 0, 8964, 0, 8964, 0, 0, 0, 10368, 0, 8964, 0, 16200, 0, 0, 11097, 0, 0, 0, 0, 8937, 0, 8937, 0, 0, 0, 7425, 0, 8946, 0, 8937, 0, 0, 0, 8937, 0, 8883, 0, 0, 0, 0, 9693]
private theorem sf236 : (List.range 81).all (fun j => fast (81*236+j) (w236[j]?.getD 0) (z236[j]?.getD 0)) = true := by decide
private theorem s236 : shard 236 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf236) j hj)
private def w237 : Array Nat := #[10935, 0, 0, 0, 0, 9234, 0, 3402, 0, 0, 0, 7776, 0, 9243, 0, 9234, 0, 0, 0, 9234, 0, 9234, 0, 0, 0, 0, 16047, 0, 0, 11421, 0, 2727, 0, 11421, 0, 0, 0, 7101, 0, 7101, 0, 0, 0, 0, 3420, 9234, 0, 0, 0, 0, 11430, 0, 3411, 0, 0, 11421, 0, 11421, 0, 0, 0, 0, 16092, 11421, 0, 0, 0, 0, 9288, 0, 3456, 0, 0, 0, 16092, 0, 9288, 0, 16092, 0, 0]
private def z237 : Array Nat := #[10935, 0, 0, 0, 0, 3402, 0, 3402, 0, 0, 0, 7776, 0, 3411, 0, 3402, 0, 0, 0, 3402, 0, 9234, 0, 0, 0, 0, 11673, 0, 0, 5589, 0, 2727, 0, 3402, 0, 0, 0, 1269, 0, 2727, 0, 0, 0, 0, 5607, 11421, 0, 0, 0, 0, 3411, 0, 2979, 0, 0, 5589, 0, 11421, 0, 0, 0, 0, 11718, 8046, 0, 0, 0, 0, 3456, 0, 3456, 0, 0, 0, 10260, 0, 3456, 0, 16092, 0, 0]
private theorem sf237 : (List.range 81).all (fun j => fast (81*237+j) (w237[j]?.getD 0) (z237[j]?.getD 0)) = true := by decide
private theorem s237 : shard 237 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf237) j hj)
private def w238 : Array Nat := #[0, 0, 9234, 0, 7209, 0, 9234, 0, 0, 0, 7209, 0, 7209, 0, 0, 0, 0, 11439, 9234, 0, 0, 0, 0, 9243, 0, 3411, 0, 0, 5670, 0, 11502, 0, 0, 0, 0, 16524, 11502, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 16524, 0, 9396, 0, 16524, 0, 0, 11421, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 7938, 0, 9405, 0, 7938, 0, 0, 0, 7938, 0, 9396, 0, 0, 0, 0, 10017]
private def z238 : Array Nat := #[0, 0, 11421, 0, 1377, 0, 3402, 0, 0, 0, 1377, 0, 7209, 0, 0, 0, 0, 3420, 9234, 0, 0, 0, 0, 3411, 0, 11106, 0, 0, 5670, 0, 5670, 0, 0, 0, 0, 11826, 5670, 0, 0, 0, 0, 7938, 0, 3456, 0, 0, 0, 12150, 0, 3564, 0, 16524, 0, 0, 11421, 0, 0, 0, 0, 7938, 0, 3429, 0, 0, 0, 7803, 0, 3573, 0, 7938, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 0, 9693]
private theorem sf238 : (List.range 81).all (fun j => fast (81*238+j) (w238[j]?.getD 0) (z238[j]?.getD 0)) = true := by decide
private theorem s238 : shard 238 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf238) j hj)
private def w239 : Array Nat := #[0, 11421, 0, 15795, 0, 0, 0, 0, 16200, 11421, 0, 0, 0, 0, 9396, 0, 9396, 0, 0, 0, 10368, 0, 9396, 0, 16200, 0, 0, 11421, 0, 0, 0, 0, 7857, 0, 3483, 0, 0, 0, 7857, 0, 3492, 0, 7857, 0, 0, 0, 7857, 0, 9315, 0, 0, 0, 0, 10125, 0, 0, 11583, 0, 7236, 0, 9396, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 9450, 9396, 0, 0, 0, 0, 9450, 0, 9450, 0]
private def z239 : Array Nat := #[0, 5589, 0, 11016, 0, 0, 0, 0, 10368, 11421, 0, 0, 0, 0, 7938, 0, 3564, 0, 0, 0, 10368, 0, 9396, 0, 10368, 0, 0, 5589, 0, 0, 0, 0, 3564, 0, 3564, 0, 0, 0, 7938, 0, 3492, 0, 3564, 0, 0, 0, 3564, 0, 3483, 0, 0, 0, 0, 10125, 0, 0, 7938, 0, 2862, 0, 11583, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 3618, 11583, 0, 0, 0, 0, 9450, 0, 3618, 0]
private theorem sf239 : (List.range 81).all (fun j => fast (81*239+j) (w239[j]?.getD 0) (z239[j]?.getD 0)) = true := by decide
private theorem s239 : shard 239 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf239) j hj)
private def w240 : Array Nat := #[0, 0, 11421, 0, 11424, 0, 9234, 0, 0, 0, 9243, 0, 9243, 0, 0, 0, 0, 11439, 9234, 0, 0, 0, 0, 9243, 0, 11430, 0, 0, 11178, 0, 15552, 0, 0, 0, 0, 12150, 11178, 0, 0, 0, 0, 9288, 0, 9288, 0, 0, 0, 12150, 0, 9288, 0, 16524, 0, 0, 11178, 0, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 7803, 0, 9270, 0, 9261, 0, 0, 0, 9261, 0, 9261, 0, 0, 0, 0, 10017]
private def z240 : Array Nat := #[0, 0, 7776, 0, 5592, 0, 11421, 0, 0, 0, 11430, 0, 9243, 0, 0, 0, 0, 5607, 11421, 0, 0, 0, 0, 11430, 0, 3411, 0, 0, 5346, 0, 11448, 0, 0, 0, 0, 12150, 11178, 0, 0, 0, 0, 7830, 0, 3456, 0, 0, 0, 12150, 0, 9288, 0, 12150, 0, 0, 11178, 0, 0, 0, 0, 7803, 0, 3429, 0, 0, 0, 7803, 0, 9270, 0, 7803, 0, 0, 0, 7803, 0, 9261, 0, 0, 0, 0, 10017]
private theorem sf240 : (List.range 81).all (fun j => fast (81*240+j) (w240[j]?.getD 0) (z240[j]?.getD 0)) = true := by decide
private theorem s240 : shard 240 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf240) j hj)
private def w241 : Array Nat := #[0, 15552, 0, 15552, 0, 0, 0, 0, 16524, 15552, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 16524, 0, 9396, 0, 16524, 0, 0, 15552, 0, 0, 0, 0, 9153, 0, 3321, 0, 0, 0, 7695, 0, 9162, 0, 9153, 0, 0, 0, 9153, 0, 9153, 0, 0, 0, 0, 10125, 0, 0, 7938, 0, 7236, 0, 11583, 0, 0, 0, 7236, 0, 7236, 0, 0, 0, 0, 7992, 11583, 0, 0, 0, 0, 9450, 0, 9450, 0]
private def z241 : Array Nat := #[0, 5670, 0, 15552, 0, 0, 0, 0, 12150, 11178, 0, 0, 0, 0, 7938, 0, 7938, 0, 0, 0, 10692, 0, 7938, 0, 16524, 0, 0, 5427, 0, 0, 0, 0, 3321, 0, 3321, 0, 0, 0, 7695, 0, 3330, 0, 3321, 0, 0, 0, 3321, 0, 9153, 0, 0, 0, 0, 10017, 0, 0, 11448, 0, 7236, 0, 7938, 0, 0, 0, 7965, 0, 7236, 0, 0, 0, 0, 7992, 7938, 0, 0, 0, 0, 7992, 0, 3618, 0]
private theorem sf241 : (List.range 81).all (fun j => fast (81*241+j) (w241[j]?.getD 0) (z241[j]?.getD 0)) = true := by decide
private theorem s241 : shard 241 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf241) j hj)
private def w242 : Array Nat := #[15552, 0, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 7857, 0, 9324, 0, 7857, 0, 0, 0, 7857, 0, 9315, 0, 0, 0, 0, 10125, 0, 0, 7857, 0, 7182, 0, 11502, 0, 0, 0, 7182, 0, 7182, 0, 0, 0, 0, 9450, 11502, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 5670, 0, 11502, 0, 0, 0, 0, 12312, 8586, 0, 0, 0, 0, 9423, 0, 9423, 0, 0, 0, 12312, 0, 9423, 0, 16686, 0, 0]
private def z242 : Array Nat := #[11421, 0, 0, 0, 0, 7857, 0, 3321, 0, 0, 0, 7695, 0, 3492, 0, 7857, 0, 0, 0, 7857, 0, 7857, 0, 0, 0, 0, 10125, 0, 0, 11340, 0, 1350, 0, 5670, 0, 0, 0, 1350, 0, 7182, 0, 0, 0, 0, 7992, 7857, 0, 0, 0, 0, 9450, 0, 9450, 0, 0, 11340, 0, 11340, 0, 0, 0, 0, 12312, 11340, 0, 0, 0, 0, 7911, 0, 7965, 0, 0, 0, 12204, 0, 9423, 0, 10854, 0, 0]
private theorem sf242 : (List.range 81).all (fun j => fast (81*242+j) (w242[j]?.getD 0) (z242[j]?.getD 0)) = true := by decide
private theorem s242 : shard 242 = true := by
  unfold shard
  apply List.all_eq_true.mpr
  intro j hj
  exact fast_sound _ _ _ ((List.all_eq_true.mp sf242) j hj)
private theorem allShards (q : Nat) (hq : q < 243) : shard q = true := by
  by_cases h121 : q < 121
  · by_cases h60 : q < 60
    · by_cases h30 : q < 30
      · by_cases h15 : q < 15
        · by_cases h7 : q < 7
          · by_cases h3 : q < 3
            · by_cases h1 : q < 1
              · have hqeq : q = 0 := by omega
                rw [hqeq]
                exact s0
              · by_cases h2 : q < 2
                · have hqeq : q = 1 := by omega
                  rw [hqeq]
                  exact s1
                · have hqeq : q = 2 := by omega
                  rw [hqeq]
                  exact s2
            · by_cases h5 : q < 5
              · by_cases h4 : q < 4
                · have hqeq : q = 3 := by omega
                  rw [hqeq]
                  exact s3
                · have hqeq : q = 4 := by omega
                  rw [hqeq]
                  exact s4
              · by_cases h6 : q < 6
                · have hqeq : q = 5 := by omega
                  rw [hqeq]
                  exact s5
                · have hqeq : q = 6 := by omega
                  rw [hqeq]
                  exact s6
          · by_cases h11 : q < 11
            · by_cases h9 : q < 9
              · by_cases h8 : q < 8
                · have hqeq : q = 7 := by omega
                  rw [hqeq]
                  exact s7
                · have hqeq : q = 8 := by omega
                  rw [hqeq]
                  exact s8
              · by_cases h10 : q < 10
                · have hqeq : q = 9 := by omega
                  rw [hqeq]
                  exact s9
                · have hqeq : q = 10 := by omega
                  rw [hqeq]
                  exact s10
            · by_cases h13 : q < 13
              · by_cases h12 : q < 12
                · have hqeq : q = 11 := by omega
                  rw [hqeq]
                  exact s11
                · have hqeq : q = 12 := by omega
                  rw [hqeq]
                  exact s12
              · by_cases h14 : q < 14
                · have hqeq : q = 13 := by omega
                  rw [hqeq]
                  exact s13
                · have hqeq : q = 14 := by omega
                  rw [hqeq]
                  exact s14
        · by_cases h22 : q < 22
          · by_cases h18 : q < 18
            · by_cases h16 : q < 16
              · have hqeq : q = 15 := by omega
                rw [hqeq]
                exact s15
              · by_cases h17 : q < 17
                · have hqeq : q = 16 := by omega
                  rw [hqeq]
                  exact s16
                · have hqeq : q = 17 := by omega
                  rw [hqeq]
                  exact s17
            · by_cases h20 : q < 20
              · by_cases h19 : q < 19
                · have hqeq : q = 18 := by omega
                  rw [hqeq]
                  exact s18
                · have hqeq : q = 19 := by omega
                  rw [hqeq]
                  exact s19
              · by_cases h21 : q < 21
                · have hqeq : q = 20 := by omega
                  rw [hqeq]
                  exact s20
                · have hqeq : q = 21 := by omega
                  rw [hqeq]
                  exact s21
          · by_cases h26 : q < 26
            · by_cases h24 : q < 24
              · by_cases h23 : q < 23
                · have hqeq : q = 22 := by omega
                  rw [hqeq]
                  exact s22
                · have hqeq : q = 23 := by omega
                  rw [hqeq]
                  exact s23
              · by_cases h25 : q < 25
                · have hqeq : q = 24 := by omega
                  rw [hqeq]
                  exact s24
                · have hqeq : q = 25 := by omega
                  rw [hqeq]
                  exact s25
            · by_cases h28 : q < 28
              · by_cases h27 : q < 27
                · have hqeq : q = 26 := by omega
                  rw [hqeq]
                  exact s26
                · have hqeq : q = 27 := by omega
                  rw [hqeq]
                  exact s27
              · by_cases h29 : q < 29
                · have hqeq : q = 28 := by omega
                  rw [hqeq]
                  exact s28
                · have hqeq : q = 29 := by omega
                  rw [hqeq]
                  exact s29
      · by_cases h45 : q < 45
        · by_cases h37 : q < 37
          · by_cases h33 : q < 33
            · by_cases h31 : q < 31
              · have hqeq : q = 30 := by omega
                rw [hqeq]
                exact s30
              · by_cases h32 : q < 32
                · have hqeq : q = 31 := by omega
                  rw [hqeq]
                  exact s31
                · have hqeq : q = 32 := by omega
                  rw [hqeq]
                  exact s32
            · by_cases h35 : q < 35
              · by_cases h34 : q < 34
                · have hqeq : q = 33 := by omega
                  rw [hqeq]
                  exact s33
                · have hqeq : q = 34 := by omega
                  rw [hqeq]
                  exact s34
              · by_cases h36 : q < 36
                · have hqeq : q = 35 := by omega
                  rw [hqeq]
                  exact s35
                · have hqeq : q = 36 := by omega
                  rw [hqeq]
                  exact s36
          · by_cases h41 : q < 41
            · by_cases h39 : q < 39
              · by_cases h38 : q < 38
                · have hqeq : q = 37 := by omega
                  rw [hqeq]
                  exact s37
                · have hqeq : q = 38 := by omega
                  rw [hqeq]
                  exact s38
              · by_cases h40 : q < 40
                · have hqeq : q = 39 := by omega
                  rw [hqeq]
                  exact s39
                · have hqeq : q = 40 := by omega
                  rw [hqeq]
                  exact s40
            · by_cases h43 : q < 43
              · by_cases h42 : q < 42
                · have hqeq : q = 41 := by omega
                  rw [hqeq]
                  exact s41
                · have hqeq : q = 42 := by omega
                  rw [hqeq]
                  exact s42
              · by_cases h44 : q < 44
                · have hqeq : q = 43 := by omega
                  rw [hqeq]
                  exact s43
                · have hqeq : q = 44 := by omega
                  rw [hqeq]
                  exact s44
        · by_cases h52 : q < 52
          · by_cases h48 : q < 48
            · by_cases h46 : q < 46
              · have hqeq : q = 45 := by omega
                rw [hqeq]
                exact s45
              · by_cases h47 : q < 47
                · have hqeq : q = 46 := by omega
                  rw [hqeq]
                  exact s46
                · have hqeq : q = 47 := by omega
                  rw [hqeq]
                  exact s47
            · by_cases h50 : q < 50
              · by_cases h49 : q < 49
                · have hqeq : q = 48 := by omega
                  rw [hqeq]
                  exact s48
                · have hqeq : q = 49 := by omega
                  rw [hqeq]
                  exact s49
              · by_cases h51 : q < 51
                · have hqeq : q = 50 := by omega
                  rw [hqeq]
                  exact s50
                · have hqeq : q = 51 := by omega
                  rw [hqeq]
                  exact s51
          · by_cases h56 : q < 56
            · by_cases h54 : q < 54
              · by_cases h53 : q < 53
                · have hqeq : q = 52 := by omega
                  rw [hqeq]
                  exact s52
                · have hqeq : q = 53 := by omega
                  rw [hqeq]
                  exact s53
              · by_cases h55 : q < 55
                · have hqeq : q = 54 := by omega
                  rw [hqeq]
                  exact s54
                · have hqeq : q = 55 := by omega
                  rw [hqeq]
                  exact s55
            · by_cases h58 : q < 58
              · by_cases h57 : q < 57
                · have hqeq : q = 56 := by omega
                  rw [hqeq]
                  exact s56
                · have hqeq : q = 57 := by omega
                  rw [hqeq]
                  exact s57
              · by_cases h59 : q < 59
                · have hqeq : q = 58 := by omega
                  rw [hqeq]
                  exact s58
                · have hqeq : q = 59 := by omega
                  rw [hqeq]
                  exact s59
    · by_cases h90 : q < 90
      · by_cases h75 : q < 75
        · by_cases h67 : q < 67
          · by_cases h63 : q < 63
            · by_cases h61 : q < 61
              · have hqeq : q = 60 := by omega
                rw [hqeq]
                exact s60
              · by_cases h62 : q < 62
                · have hqeq : q = 61 := by omega
                  rw [hqeq]
                  exact s61
                · have hqeq : q = 62 := by omega
                  rw [hqeq]
                  exact s62
            · by_cases h65 : q < 65
              · by_cases h64 : q < 64
                · have hqeq : q = 63 := by omega
                  rw [hqeq]
                  exact s63
                · have hqeq : q = 64 := by omega
                  rw [hqeq]
                  exact s64
              · by_cases h66 : q < 66
                · have hqeq : q = 65 := by omega
                  rw [hqeq]
                  exact s65
                · have hqeq : q = 66 := by omega
                  rw [hqeq]
                  exact s66
          · by_cases h71 : q < 71
            · by_cases h69 : q < 69
              · by_cases h68 : q < 68
                · have hqeq : q = 67 := by omega
                  rw [hqeq]
                  exact s67
                · have hqeq : q = 68 := by omega
                  rw [hqeq]
                  exact s68
              · by_cases h70 : q < 70
                · have hqeq : q = 69 := by omega
                  rw [hqeq]
                  exact s69
                · have hqeq : q = 70 := by omega
                  rw [hqeq]
                  exact s70
            · by_cases h73 : q < 73
              · by_cases h72 : q < 72
                · have hqeq : q = 71 := by omega
                  rw [hqeq]
                  exact s71
                · have hqeq : q = 72 := by omega
                  rw [hqeq]
                  exact s72
              · by_cases h74 : q < 74
                · have hqeq : q = 73 := by omega
                  rw [hqeq]
                  exact s73
                · have hqeq : q = 74 := by omega
                  rw [hqeq]
                  exact s74
        · by_cases h82 : q < 82
          · by_cases h78 : q < 78
            · by_cases h76 : q < 76
              · have hqeq : q = 75 := by omega
                rw [hqeq]
                exact s75
              · by_cases h77 : q < 77
                · have hqeq : q = 76 := by omega
                  rw [hqeq]
                  exact s76
                · have hqeq : q = 77 := by omega
                  rw [hqeq]
                  exact s77
            · by_cases h80 : q < 80
              · by_cases h79 : q < 79
                · have hqeq : q = 78 := by omega
                  rw [hqeq]
                  exact s78
                · have hqeq : q = 79 := by omega
                  rw [hqeq]
                  exact s79
              · by_cases h81 : q < 81
                · have hqeq : q = 80 := by omega
                  rw [hqeq]
                  exact s80
                · have hqeq : q = 81 := by omega
                  rw [hqeq]
                  exact s81
          · by_cases h86 : q < 86
            · by_cases h84 : q < 84
              · by_cases h83 : q < 83
                · have hqeq : q = 82 := by omega
                  rw [hqeq]
                  exact s82
                · have hqeq : q = 83 := by omega
                  rw [hqeq]
                  exact s83
              · by_cases h85 : q < 85
                · have hqeq : q = 84 := by omega
                  rw [hqeq]
                  exact s84
                · have hqeq : q = 85 := by omega
                  rw [hqeq]
                  exact s85
            · by_cases h88 : q < 88
              · by_cases h87 : q < 87
                · have hqeq : q = 86 := by omega
                  rw [hqeq]
                  exact s86
                · have hqeq : q = 87 := by omega
                  rw [hqeq]
                  exact s87
              · by_cases h89 : q < 89
                · have hqeq : q = 88 := by omega
                  rw [hqeq]
                  exact s88
                · have hqeq : q = 89 := by omega
                  rw [hqeq]
                  exact s89
      · by_cases h105 : q < 105
        · by_cases h97 : q < 97
          · by_cases h93 : q < 93
            · by_cases h91 : q < 91
              · have hqeq : q = 90 := by omega
                rw [hqeq]
                exact s90
              · by_cases h92 : q < 92
                · have hqeq : q = 91 := by omega
                  rw [hqeq]
                  exact s91
                · have hqeq : q = 92 := by omega
                  rw [hqeq]
                  exact s92
            · by_cases h95 : q < 95
              · by_cases h94 : q < 94
                · have hqeq : q = 93 := by omega
                  rw [hqeq]
                  exact s93
                · have hqeq : q = 94 := by omega
                  rw [hqeq]
                  exact s94
              · by_cases h96 : q < 96
                · have hqeq : q = 95 := by omega
                  rw [hqeq]
                  exact s95
                · have hqeq : q = 96 := by omega
                  rw [hqeq]
                  exact s96
          · by_cases h101 : q < 101
            · by_cases h99 : q < 99
              · by_cases h98 : q < 98
                · have hqeq : q = 97 := by omega
                  rw [hqeq]
                  exact s97
                · have hqeq : q = 98 := by omega
                  rw [hqeq]
                  exact s98
              · by_cases h100 : q < 100
                · have hqeq : q = 99 := by omega
                  rw [hqeq]
                  exact s99
                · have hqeq : q = 100 := by omega
                  rw [hqeq]
                  exact s100
            · by_cases h103 : q < 103
              · by_cases h102 : q < 102
                · have hqeq : q = 101 := by omega
                  rw [hqeq]
                  exact s101
                · have hqeq : q = 102 := by omega
                  rw [hqeq]
                  exact s102
              · by_cases h104 : q < 104
                · have hqeq : q = 103 := by omega
                  rw [hqeq]
                  exact s103
                · have hqeq : q = 104 := by omega
                  rw [hqeq]
                  exact s104
        · by_cases h113 : q < 113
          · by_cases h109 : q < 109
            · by_cases h107 : q < 107
              · by_cases h106 : q < 106
                · have hqeq : q = 105 := by omega
                  rw [hqeq]
                  exact s105
                · have hqeq : q = 106 := by omega
                  rw [hqeq]
                  exact s106
              · by_cases h108 : q < 108
                · have hqeq : q = 107 := by omega
                  rw [hqeq]
                  exact s107
                · have hqeq : q = 108 := by omega
                  rw [hqeq]
                  exact s108
            · by_cases h111 : q < 111
              · by_cases h110 : q < 110
                · have hqeq : q = 109 := by omega
                  rw [hqeq]
                  exact s109
                · have hqeq : q = 110 := by omega
                  rw [hqeq]
                  exact s110
              · by_cases h112 : q < 112
                · have hqeq : q = 111 := by omega
                  rw [hqeq]
                  exact s111
                · have hqeq : q = 112 := by omega
                  rw [hqeq]
                  exact s112
          · by_cases h117 : q < 117
            · by_cases h115 : q < 115
              · by_cases h114 : q < 114
                · have hqeq : q = 113 := by omega
                  rw [hqeq]
                  exact s113
                · have hqeq : q = 114 := by omega
                  rw [hqeq]
                  exact s114
              · by_cases h116 : q < 116
                · have hqeq : q = 115 := by omega
                  rw [hqeq]
                  exact s115
                · have hqeq : q = 116 := by omega
                  rw [hqeq]
                  exact s116
            · by_cases h119 : q < 119
              · by_cases h118 : q < 118
                · have hqeq : q = 117 := by omega
                  rw [hqeq]
                  exact s117
                · have hqeq : q = 118 := by omega
                  rw [hqeq]
                  exact s118
              · by_cases h120 : q < 120
                · have hqeq : q = 119 := by omega
                  rw [hqeq]
                  exact s119
                · have hqeq : q = 120 := by omega
                  rw [hqeq]
                  exact s120
  · by_cases h182 : q < 182
    · by_cases h151 : q < 151
      · by_cases h136 : q < 136
        · by_cases h128 : q < 128
          · by_cases h124 : q < 124
            · by_cases h122 : q < 122
              · have hqeq : q = 121 := by omega
                rw [hqeq]
                exact s121
              · by_cases h123 : q < 123
                · have hqeq : q = 122 := by omega
                  rw [hqeq]
                  exact s122
                · have hqeq : q = 123 := by omega
                  rw [hqeq]
                  exact s123
            · by_cases h126 : q < 126
              · by_cases h125 : q < 125
                · have hqeq : q = 124 := by omega
                  rw [hqeq]
                  exact s124
                · have hqeq : q = 125 := by omega
                  rw [hqeq]
                  exact s125
              · by_cases h127 : q < 127
                · have hqeq : q = 126 := by omega
                  rw [hqeq]
                  exact s126
                · have hqeq : q = 127 := by omega
                  rw [hqeq]
                  exact s127
          · by_cases h132 : q < 132
            · by_cases h130 : q < 130
              · by_cases h129 : q < 129
                · have hqeq : q = 128 := by omega
                  rw [hqeq]
                  exact s128
                · have hqeq : q = 129 := by omega
                  rw [hqeq]
                  exact s129
              · by_cases h131 : q < 131
                · have hqeq : q = 130 := by omega
                  rw [hqeq]
                  exact s130
                · have hqeq : q = 131 := by omega
                  rw [hqeq]
                  exact s131
            · by_cases h134 : q < 134
              · by_cases h133 : q < 133
                · have hqeq : q = 132 := by omega
                  rw [hqeq]
                  exact s132
                · have hqeq : q = 133 := by omega
                  rw [hqeq]
                  exact s133
              · by_cases h135 : q < 135
                · have hqeq : q = 134 := by omega
                  rw [hqeq]
                  exact s134
                · have hqeq : q = 135 := by omega
                  rw [hqeq]
                  exact s135
        · by_cases h143 : q < 143
          · by_cases h139 : q < 139
            · by_cases h137 : q < 137
              · have hqeq : q = 136 := by omega
                rw [hqeq]
                exact s136
              · by_cases h138 : q < 138
                · have hqeq : q = 137 := by omega
                  rw [hqeq]
                  exact s137
                · have hqeq : q = 138 := by omega
                  rw [hqeq]
                  exact s138
            · by_cases h141 : q < 141
              · by_cases h140 : q < 140
                · have hqeq : q = 139 := by omega
                  rw [hqeq]
                  exact s139
                · have hqeq : q = 140 := by omega
                  rw [hqeq]
                  exact s140
              · by_cases h142 : q < 142
                · have hqeq : q = 141 := by omega
                  rw [hqeq]
                  exact s141
                · have hqeq : q = 142 := by omega
                  rw [hqeq]
                  exact s142
          · by_cases h147 : q < 147
            · by_cases h145 : q < 145
              · by_cases h144 : q < 144
                · have hqeq : q = 143 := by omega
                  rw [hqeq]
                  exact s143
                · have hqeq : q = 144 := by omega
                  rw [hqeq]
                  exact s144
              · by_cases h146 : q < 146
                · have hqeq : q = 145 := by omega
                  rw [hqeq]
                  exact s145
                · have hqeq : q = 146 := by omega
                  rw [hqeq]
                  exact s146
            · by_cases h149 : q < 149
              · by_cases h148 : q < 148
                · have hqeq : q = 147 := by omega
                  rw [hqeq]
                  exact s147
                · have hqeq : q = 148 := by omega
                  rw [hqeq]
                  exact s148
              · by_cases h150 : q < 150
                · have hqeq : q = 149 := by omega
                  rw [hqeq]
                  exact s149
                · have hqeq : q = 150 := by omega
                  rw [hqeq]
                  exact s150
      · by_cases h166 : q < 166
        · by_cases h158 : q < 158
          · by_cases h154 : q < 154
            · by_cases h152 : q < 152
              · have hqeq : q = 151 := by omega
                rw [hqeq]
                exact s151
              · by_cases h153 : q < 153
                · have hqeq : q = 152 := by omega
                  rw [hqeq]
                  exact s152
                · have hqeq : q = 153 := by omega
                  rw [hqeq]
                  exact s153
            · by_cases h156 : q < 156
              · by_cases h155 : q < 155
                · have hqeq : q = 154 := by omega
                  rw [hqeq]
                  exact s154
                · have hqeq : q = 155 := by omega
                  rw [hqeq]
                  exact s155
              · by_cases h157 : q < 157
                · have hqeq : q = 156 := by omega
                  rw [hqeq]
                  exact s156
                · have hqeq : q = 157 := by omega
                  rw [hqeq]
                  exact s157
          · by_cases h162 : q < 162
            · by_cases h160 : q < 160
              · by_cases h159 : q < 159
                · have hqeq : q = 158 := by omega
                  rw [hqeq]
                  exact s158
                · have hqeq : q = 159 := by omega
                  rw [hqeq]
                  exact s159
              · by_cases h161 : q < 161
                · have hqeq : q = 160 := by omega
                  rw [hqeq]
                  exact s160
                · have hqeq : q = 161 := by omega
                  rw [hqeq]
                  exact s161
            · by_cases h164 : q < 164
              · by_cases h163 : q < 163
                · have hqeq : q = 162 := by omega
                  rw [hqeq]
                  exact s162
                · have hqeq : q = 163 := by omega
                  rw [hqeq]
                  exact s163
              · by_cases h165 : q < 165
                · have hqeq : q = 164 := by omega
                  rw [hqeq]
                  exact s164
                · have hqeq : q = 165 := by omega
                  rw [hqeq]
                  exact s165
        · by_cases h174 : q < 174
          · by_cases h170 : q < 170
            · by_cases h168 : q < 168
              · by_cases h167 : q < 167
                · have hqeq : q = 166 := by omega
                  rw [hqeq]
                  exact s166
                · have hqeq : q = 167 := by omega
                  rw [hqeq]
                  exact s167
              · by_cases h169 : q < 169
                · have hqeq : q = 168 := by omega
                  rw [hqeq]
                  exact s168
                · have hqeq : q = 169 := by omega
                  rw [hqeq]
                  exact s169
            · by_cases h172 : q < 172
              · by_cases h171 : q < 171
                · have hqeq : q = 170 := by omega
                  rw [hqeq]
                  exact s170
                · have hqeq : q = 171 := by omega
                  rw [hqeq]
                  exact s171
              · by_cases h173 : q < 173
                · have hqeq : q = 172 := by omega
                  rw [hqeq]
                  exact s172
                · have hqeq : q = 173 := by omega
                  rw [hqeq]
                  exact s173
          · by_cases h178 : q < 178
            · by_cases h176 : q < 176
              · by_cases h175 : q < 175
                · have hqeq : q = 174 := by omega
                  rw [hqeq]
                  exact s174
                · have hqeq : q = 175 := by omega
                  rw [hqeq]
                  exact s175
              · by_cases h177 : q < 177
                · have hqeq : q = 176 := by omega
                  rw [hqeq]
                  exact s176
                · have hqeq : q = 177 := by omega
                  rw [hqeq]
                  exact s177
            · by_cases h180 : q < 180
              · by_cases h179 : q < 179
                · have hqeq : q = 178 := by omega
                  rw [hqeq]
                  exact s178
                · have hqeq : q = 179 := by omega
                  rw [hqeq]
                  exact s179
              · by_cases h181 : q < 181
                · have hqeq : q = 180 := by omega
                  rw [hqeq]
                  exact s180
                · have hqeq : q = 181 := by omega
                  rw [hqeq]
                  exact s181
    · by_cases h212 : q < 212
      · by_cases h197 : q < 197
        · by_cases h189 : q < 189
          · by_cases h185 : q < 185
            · by_cases h183 : q < 183
              · have hqeq : q = 182 := by omega
                rw [hqeq]
                exact s182
              · by_cases h184 : q < 184
                · have hqeq : q = 183 := by omega
                  rw [hqeq]
                  exact s183
                · have hqeq : q = 184 := by omega
                  rw [hqeq]
                  exact s184
            · by_cases h187 : q < 187
              · by_cases h186 : q < 186
                · have hqeq : q = 185 := by omega
                  rw [hqeq]
                  exact s185
                · have hqeq : q = 186 := by omega
                  rw [hqeq]
                  exact s186
              · by_cases h188 : q < 188
                · have hqeq : q = 187 := by omega
                  rw [hqeq]
                  exact s187
                · have hqeq : q = 188 := by omega
                  rw [hqeq]
                  exact s188
          · by_cases h193 : q < 193
            · by_cases h191 : q < 191
              · by_cases h190 : q < 190
                · have hqeq : q = 189 := by omega
                  rw [hqeq]
                  exact s189
                · have hqeq : q = 190 := by omega
                  rw [hqeq]
                  exact s190
              · by_cases h192 : q < 192
                · have hqeq : q = 191 := by omega
                  rw [hqeq]
                  exact s191
                · have hqeq : q = 192 := by omega
                  rw [hqeq]
                  exact s192
            · by_cases h195 : q < 195
              · by_cases h194 : q < 194
                · have hqeq : q = 193 := by omega
                  rw [hqeq]
                  exact s193
                · have hqeq : q = 194 := by omega
                  rw [hqeq]
                  exact s194
              · by_cases h196 : q < 196
                · have hqeq : q = 195 := by omega
                  rw [hqeq]
                  exact s195
                · have hqeq : q = 196 := by omega
                  rw [hqeq]
                  exact s196
        · by_cases h204 : q < 204
          · by_cases h200 : q < 200
            · by_cases h198 : q < 198
              · have hqeq : q = 197 := by omega
                rw [hqeq]
                exact s197
              · by_cases h199 : q < 199
                · have hqeq : q = 198 := by omega
                  rw [hqeq]
                  exact s198
                · have hqeq : q = 199 := by omega
                  rw [hqeq]
                  exact s199
            · by_cases h202 : q < 202
              · by_cases h201 : q < 201
                · have hqeq : q = 200 := by omega
                  rw [hqeq]
                  exact s200
                · have hqeq : q = 201 := by omega
                  rw [hqeq]
                  exact s201
              · by_cases h203 : q < 203
                · have hqeq : q = 202 := by omega
                  rw [hqeq]
                  exact s202
                · have hqeq : q = 203 := by omega
                  rw [hqeq]
                  exact s203
          · by_cases h208 : q < 208
            · by_cases h206 : q < 206
              · by_cases h205 : q < 205
                · have hqeq : q = 204 := by omega
                  rw [hqeq]
                  exact s204
                · have hqeq : q = 205 := by omega
                  rw [hqeq]
                  exact s205
              · by_cases h207 : q < 207
                · have hqeq : q = 206 := by omega
                  rw [hqeq]
                  exact s206
                · have hqeq : q = 207 := by omega
                  rw [hqeq]
                  exact s207
            · by_cases h210 : q < 210
              · by_cases h209 : q < 209
                · have hqeq : q = 208 := by omega
                  rw [hqeq]
                  exact s208
                · have hqeq : q = 209 := by omega
                  rw [hqeq]
                  exact s209
              · by_cases h211 : q < 211
                · have hqeq : q = 210 := by omega
                  rw [hqeq]
                  exact s210
                · have hqeq : q = 211 := by omega
                  rw [hqeq]
                  exact s211
      · by_cases h227 : q < 227
        · by_cases h219 : q < 219
          · by_cases h215 : q < 215
            · by_cases h213 : q < 213
              · have hqeq : q = 212 := by omega
                rw [hqeq]
                exact s212
              · by_cases h214 : q < 214
                · have hqeq : q = 213 := by omega
                  rw [hqeq]
                  exact s213
                · have hqeq : q = 214 := by omega
                  rw [hqeq]
                  exact s214
            · by_cases h217 : q < 217
              · by_cases h216 : q < 216
                · have hqeq : q = 215 := by omega
                  rw [hqeq]
                  exact s215
                · have hqeq : q = 216 := by omega
                  rw [hqeq]
                  exact s216
              · by_cases h218 : q < 218
                · have hqeq : q = 217 := by omega
                  rw [hqeq]
                  exact s217
                · have hqeq : q = 218 := by omega
                  rw [hqeq]
                  exact s218
          · by_cases h223 : q < 223
            · by_cases h221 : q < 221
              · by_cases h220 : q < 220
                · have hqeq : q = 219 := by omega
                  rw [hqeq]
                  exact s219
                · have hqeq : q = 220 := by omega
                  rw [hqeq]
                  exact s220
              · by_cases h222 : q < 222
                · have hqeq : q = 221 := by omega
                  rw [hqeq]
                  exact s221
                · have hqeq : q = 222 := by omega
                  rw [hqeq]
                  exact s222
            · by_cases h225 : q < 225
              · by_cases h224 : q < 224
                · have hqeq : q = 223 := by omega
                  rw [hqeq]
                  exact s223
                · have hqeq : q = 224 := by omega
                  rw [hqeq]
                  exact s224
              · by_cases h226 : q < 226
                · have hqeq : q = 225 := by omega
                  rw [hqeq]
                  exact s225
                · have hqeq : q = 226 := by omega
                  rw [hqeq]
                  exact s226
        · by_cases h235 : q < 235
          · by_cases h231 : q < 231
            · by_cases h229 : q < 229
              · by_cases h228 : q < 228
                · have hqeq : q = 227 := by omega
                  rw [hqeq]
                  exact s227
                · have hqeq : q = 228 := by omega
                  rw [hqeq]
                  exact s228
              · by_cases h230 : q < 230
                · have hqeq : q = 229 := by omega
                  rw [hqeq]
                  exact s229
                · have hqeq : q = 230 := by omega
                  rw [hqeq]
                  exact s230
            · by_cases h233 : q < 233
              · by_cases h232 : q < 232
                · have hqeq : q = 231 := by omega
                  rw [hqeq]
                  exact s231
                · have hqeq : q = 232 := by omega
                  rw [hqeq]
                  exact s232
              · by_cases h234 : q < 234
                · have hqeq : q = 233 := by omega
                  rw [hqeq]
                  exact s233
                · have hqeq : q = 234 := by omega
                  rw [hqeq]
                  exact s234
          · by_cases h239 : q < 239
            · by_cases h237 : q < 237
              · by_cases h236 : q < 236
                · have hqeq : q = 235 := by omega
                  rw [hqeq]
                  exact s235
                · have hqeq : q = 236 := by omega
                  rw [hqeq]
                  exact s236
              · by_cases h238 : q < 238
                · have hqeq : q = 237 := by omega
                  rw [hqeq]
                  exact s237
                · have hqeq : q = 238 := by omega
                  rw [hqeq]
                  exact s238
            · by_cases h241 : q < 241
              · by_cases h240 : q < 240
                · have hqeq : q = 239 := by omega
                  rw [hqeq]
                  exact s239
                · have hqeq : q = 240 := by omega
                  rw [hqeq]
                  exact s240
              · by_cases h242 : q < 242
                · have hqeq : q = 241 := by omega
                  rw [hqeq]
                  exact s241
                · have hqeq : q = 242 := by omega
                  rw [hqeq]
                  exact s242
theorem expanded (r : Nat) (hr : r < 19683) : check r = true := by
  have hs : shard (r/81) = true := allShards (r/81) (by omega)
  have hm : r % 81 ∈ List.range 81 := List.mem_range.mpr (by omega)
  have hh := (List.all_eq_true.mp hs) (r%81) hm
  have he : 81*(r/81)+r%81 = r := by omega
  rwa [he] at hh
theorem exceptionTotals :
    exceptions.all (fun r => ((active r).foldl (fun h e => h+e.2) 0) == 4) = true := by decide
theorem shiftedBand (h u t x y : Nat)
    (lo : h+1 ≤ x+t) (hi : x ≤ h+t)
    (dlo : x+u ≤ y+1) (dhi : y ≤ x+u+1) :
    h+u+1 ≤ y+(t+1) ∧ y ≤ h+u+(t+1) := by omega
#print axioms expanded
#print axioms exceptionTotals
#print axioms shiftedBand

def residueTotal (r : Nat) : Nat := (active r).foldl (fun h e => h+e.2) 0
theorem accepted (r : Nat) (hr : r < 19683) (ht : residueTotal r % 3 = 1) :
  search false ((residueTotal r-1)/3) (active r) [] = true ∧
    search true ((residueTotal r-1)/3) (active r) [] = !exceptions.contains r := by
  have hh := expanded r hr
  unfold check at hh
  change (if residueTotal r % 3 == 1 then
      search false ((residueTotal r-1)/3) (active r) [] &&
        (search true ((residueTotal r-1)/3) (active r) [] == !exceptions.contains r)
      else !exceptions.contains r) = true at hh
  simpa [ht] using hh
theorem shiftedBandGeneral (h u t d x y : Nat)
    (lo : h+1 ≤ x+t) (hi : x ≤ h+t)
    (dlo : x+u ≤ y+d) (dhi : y ≤ x+u+d) :
    h+u+1 ≤ y+(t+d) ∧ y ≤ h+u+(t+d) := by omega
#print axioms accepted
#print axioms shiftedBandGeneral

theorem prefixCertificate (r : Nat) (hr : r<19683) (ht : residueTotal r % 3 = 1) :
    (∃ out, planned (active r) out ∧ good false ((residueTotal r-1)/3) out.reverse = true) ∧
    ((∃ out, planned (active r) out ∧ good true ((residueTotal r-1)/3) out.reverse = true) ↔
      exceptions.contains r = false) := by
  obtain ⟨hp, hn⟩ := accepted r hr ht
  constructor
  · simpa using (search_spec false _ _ []).mp hp
  · have he := search_spec true ((residueTotal r-1)/3) (active r) []
    simp only [List.append_nil] at he
    rw [← he, hn]
    simp
#print axioms prefixCertificate
end TokushigeResidue
