import MathProofs.PolyspacePoset.Returns

/-! Pack the actual serial files in one contiguous bit array.
Only the first bit of an unused record is inspected. Both encoding
and decoding here specify the data representation. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n b t s u v : ℕ} {p : Machine.Matrix n} {m : Memory}
  {l r : MatrixFile n (Point p)}

def packCell (c : Cell) :=
  c.full :: (c.row ++ (c.left ++ (c.right ++ (c.score ++ c.word))))

def rawFile (xs : MatrixFile n (Point p)) := xs.flatMap (fun a => packCell (writeCell a))

def image (xs : MatrixFile n (Point p)) :=
  rawFile xs ++ List.replicate (boardBits n - fileBits xs) false

theorem raw_size (xs : MatrixFile n (Point p)) : (rawFile xs).length = fileBits xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (packCell (writeCell a) ++ rawFile xs).length = (writeCell a).bits + fileBits xs
    simp only [List.length_append,ih,packCell,List.length_cons,Cell.bits]
    omega

theorem image_size (h : Serial.Fits l) : (image l).length = boardBits n := by
  rw [image,List.length_append,List.length_replicate,raw_size]
  exact Nat.add_sub_of_le h.bits

def splitBits (w : ℕ) (xs : List Bool) := (xs.take w,xs.drop w)

theorem split_append (w : ℕ) {xs : List Bool} (ys : List Bool) (h : xs.length = w) :
    splitBits w (xs++ys) = (xs,ys) := by
  subst w
  simp [splitBits]

def parseCell (n : ℕ) (xs : List Bool) : Cell × List Bool :=
  let r := splitBits (Machine.field n) xs
  let l := splitBits (Machine.field n) r.2
  let z := splitBits (Machine.field n) l.2
  let s := splitBits (Machine.field n) z.2
  let w := splitBits (digits n) s.2
  (⟨true,r.1,l.1,z.1,s.1,w.1⟩,w.2)

theorem parse_one {a : Index p × Word n} (h : Short a.1) (xs : List Bool) :
    parseCell n ((packCell (writeCell a)).tail ++ xs) = (writeCell a,xs) := by
  obtain ⟨r,s⟩ := h
  have hr := field_size (n := n) (show a.1.1 ≤ Machine.field n by unfold Machine.field; omega)
  have hs := field_size (n := n) (show a.1.2.2.2 ≤ Machine.field n by unfold Machine.field; omega)
  simp only [parseCell,packCell,writeCell,List.tail_cons,List.append_assoc,
    split_append _ _ hr,split_append _ _ (field_size (tag_bound _)),
    split_append _ _ hs,split_append _ _ (binary_size _ _)]

def parse (p : Machine.Matrix n) : ℕ → List Bool → MatrixFile n (Point p)
  | 0,_ => []
  | k+1,true::xs =>
    let z := parseCell n xs
    readCell p z.1 :: parse p k z.2
  | _+1,_ => []

theorem parse_file (xs : MatrixFile n (Point p)) (pad fuel : ℕ)
    (a : xs.length ≤ fuel) (h : ∀ x ∈ xs, Short x.1) :
    parse p fuel (rawFile xs ++ List.replicate pad false) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> cases pad <;> simp [rawFile,List.replicate_succ,parse]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at a
    | succ k =>
      change parse p (k+1) ((packCell (writeCell x) ++ rawFile xs) ++ _) = _
      rw [List.append_assoc]
      change parse p (k+1) (true :: ((packCell (writeCell x)).tail ++
        (rawFile xs ++ List.replicate pad false))) = _
      rw [parse,parse_one (h _ List.mem_cons_self),cell_roundtrip]
      exact congrArg (List.cons x) (ih k (Nat.le_of_succ_le_succ a)
        (fun y hy => h y (List.mem_cons_of_mem _ hy)))

def sample (m : Memory) (b w : ℕ) := (List.finRange w).map (fun i => m (b+i.val))

theorem sample_holds {xs : List Bool} (h : Holds m b xs) :
    sample m b xs.length = xs := by
  apply List.ext_getElem
  · simp [sample]
  · intro i _ hi
    simpa [sample] using h i hi

def readBoard (p : Machine.Matrix n) (m : Memory) (b : ℕ) :=
  parse p (width n) (sample m b (boardBits n))

theorem read_image (h : Serial.Fits l) (a : Holds m b (image l)) : readBoard p m b = l := by
  unfold readBoard
  rw [← image_size h,sample_holds a]
  exact parse_file _ _ _ h.1 h.2

theorem split_holds {xs ys : List Bool} (h : Holds m b (xs++ys)) :
    Holds m b xs ∧ Holds m (b+xs.length) ys := by
  constructor
  · intro i hi
    exact (h i (by simp; omega)).trans (List.getElem_append_left hi)
  · intro i hi
    rw [Nat.add_assoc]
    have e := h (xs.length+i) (by simp [hi])
    rw [List.getElem_append_right (by omega)] at e
    simpa using e

/-- After two computations at the same scratch base, every address
below b retains its value. Each saved board can be decoded separately. -/
theorem board_slots {x y : Code} (hl : Serial.Fits l) (hr : Serial.Fits r)
    (a : Returns m (b+(boardBits n+boardBits n)) (image l) t s (run x m))
    (c : ∀ z, Agree b m z →
      Returns z (b+(boardBits n+boardBits n)) (image r) u v (run y z)) :
    let w := boardBits n
    let z := run (siblings x y b w w) m
    Agree b m z.mem ∧ Holds z.mem b (image l) ∧ Holds z.mem (b+w) (image r) ∧
    z.ticks ≤ t+w+(u+w) ∧ z.top ≤ b+(w+w+max s v) := by
  have g := sibling_returns (xs := image l) (ys := image r) (p := x) (q := y)
    (m := m) (b := b) (t := t) (s := s) (u := u) (v := v)
    (by rw [image_size hl,image_size hr]; exact a)
    (by rw [image_size hl,image_size hr]; exact c)
  rw [image_size hl,image_size hr] at g
  obtain ⟨i,j⟩ := split_holds g.out
  rw [image_size hl] at j
  exact ⟨g.pre,i,j,g.steps,g.extent⟩

theorem board_children {x y : Code} (hl : Serial.Fits l) (hr : Serial.Fits r)
    (a : Returns m (b+(boardBits n+boardBits n)) (image l) t s (run x m))
    (c : ∀ z, Agree b m z →
      Returns z (b+(boardBits n+boardBits n)) (image r) u v (run y z)) :
    let w := boardBits n
    let z := run (siblings x y b w w) m
    Agree b m z.mem ∧ readBoard p z.mem b = l ∧ readBoard p z.mem (b+w) = r ∧
    z.ticks ≤ t+w+(u+w) ∧ z.top ≤ b+(w+w+max s v) := by
  obtain ⟨u,v,w,t,s⟩ := board_slots hl hr a c
  exact ⟨u,read_image hl v,read_image hr w,t,s⟩

end PolyspacePoset.Store
