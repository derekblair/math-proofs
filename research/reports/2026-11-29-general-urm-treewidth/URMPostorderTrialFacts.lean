import URMPostorderTrialRow

namespace URMBitRun.Trial.Row

private theorem rewind (xs data : Word) (u v r : Nat) (a c z : Bool) :
    Run step ⟨.rewind,data,xs,0,u,0,v,r,[],[],a,c,z⟩ (xs.length+1)
      ⟨.first,xs.reverse ++ data,[],0,u,0,v,r,[],[],a,c,z⟩ := by
  induction xs generalizing data with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem first (data : Word) (k u v r : Nat) (a c z : Bool) :
    Run step ⟨.first,data,[],k,u,0,v,r,[],[],a,c,z⟩ (u+1)
      ⟨.second,data,[],k+u,0,0,v,r,[],[],a,c,z⟩ := by
  induction u generalizing k with
  | zero => exact .one rfl
  | succ u ih =>
    rw [show k+(u+1) = k+1+u by omega]
    exact .next rfl (ih _)

private theorem second (data : Word) (u k v r : Nat) (a c z : Bool) :
    Run step ⟨.second,data,[],u,0,k,v,r,[],[],a,c,z⟩ (v+1)
      (finish u (k+v) r data a c z) := by
  induction v generalizing k with
  | zero => exact .one rfl
  | succ v ih =>
    rw [show k+(v+1) = k+1+v by omega]
    exact .next rfl (ih _)

structure Fields where
  pre : Word
  active : Bool
  covered : Bool
  rank : Word
  gap : Word
  other : Bool
  taken : Bool
  second : Word
  tail : Word
  deriving Repr

def Fields.body (d : Fields) :=
  d.pre ++ (d.active :: d.covered :: (d.rank ++ (d.gap ++ (d.other :: d.taken :: d.second))))

def Fields.row (d : Fields) := d.body ++ d.tail

def Fields.begin (d : Fields) :=
  start d.pre.length d.gap.length d.rank.length d.row

def Fields.result (d : Fields) :=
  finish d.pre.length d.gap.length d.rank.length d.row
    (d.active && d.other) (!d.covered && !d.taken) (decide (d.rank = d.second))

def time (a b r : Nat) := 3*a+3*b+5*r+16

def space (a b r n : Nat) := n+a+b+r+7

theorem read (d : Fields) (len : d.rank.length = d.second.length) :
    Run step d.begin (time d.pre.length d.gap.length d.rank.length) d.result := by
  let rest := d.other :: d.taken :: (d.second ++ d.tail)
  let b1 := d.covered :: d.active :: d.pre.reverse
  let b2 := d.rank.reverse ++ b1
  let b3 := d.taken :: d.other :: (d.gap.reverse ++ b2)
  let a := d.active && d.other
  let c := !d.covered && !d.taken
  let z := decide (d.rank = d.second)
  have s := skip d.pre (d.active :: d.covered :: (d.rank ++ (d.gap ++ rest))) []
    0 d.gap.length d.rank.length
  have u := save d.rank (d.gap ++ rest) b1 [] d.pre.length d.gap.length d.active (!d.covered)
  have v := turn d.rank.reverse (d.gap ++ rest) b2 [] d.pre.length d.gap.length d.active (!d.covered)
  have g := gap d.gap rest b2 d.rank d.pre.length 0 d.active (!d.covered)
  have e := check d.rank d.second d.tail b3 d.pre.length d.gap.length 0 a c true len
  have w := rewind d.body.reverse d.tail d.pre.length d.gap.length d.rank.length a c z
  have x := first d.row 0 d.pre.length d.gap.length d.rank.length a c z
  have y := second d.row d.pre.length 0 d.gap.length d.rank.length a c z
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,Nat.zero_add,Bool.true_and]
    at s u v g e w x y
  have rev : d.body.reverse = d.second.reverse ++ b3 := by
    simp [Fields.body,List.reverse_append,List.append_assoc,b3,b2,b1]
  have l : d.body.length = d.pre.length+d.gap.length+2*d.rank.length+4 := by
    simp only [Fields.body,List.length_append,List.length_cons]; omega
  rw [l,rev] at w
  have head := s.append (.next rfl (.next rfl u))
  have mid := (head.append v).append g
  have endRead := mid.append (.next rfl (.next rfl e))
  have whole := ((endRead.append w).append x).append y
  rw [show time d.pre.length d.gap.length d.rank.length =
      d.pre.length+1+(d.rank.length+1+1+1)+(d.rank.length+1)+(d.gap.length+1)+
        (d.rank.length+1+1+1)+(d.pre.length+d.gap.length+2*d.rank.length+4+1)+
        (d.pre.length+1)+(d.gap.length+1) by unfold time; omega]
  simpa only [Fields.begin,Fields.result,start,Fields.row,Fields.body,List.append_assoc,
    List.cons_append,rest,a,c,z] using whole

theorem bounded (d : Fields) (len : d.rank.length = d.second.length) :
    Span step cells (space d.pre.length d.gap.length d.rank.length d.row.length)
      d.begin (time d.pre.length d.gap.length d.rank.length) d.result := by
  have r := read d len
  generalize d.result = t at r ⊢
  generalize time d.pre.length d.gap.length d.rank.length = n at r ⊢
  have eq : cells d.begin = space d.pre.length d.gap.length d.rank.length d.row.length := by
    simp [cells,Fields.begin,start,space]
  rw [← eq]
  generalize d.begin = s at r ⊢
  induction r with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih => rw [conserve _ _ e] at ih; exact .next (Nat.le_refl _) e ih

end URMBitRun.Trial.Row

#print axioms URMBitRun.Trial.Row.read
#print axioms URMBitRun.Trial.Row.bounded
