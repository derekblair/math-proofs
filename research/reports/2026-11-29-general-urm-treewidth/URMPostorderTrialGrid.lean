import URMPostorderTrialOrder

namespace URMBitRun.Trial

variable {A B R C : Type}

/-- Split the trial index into a row number and a low field. Padding
and rejections are independent. A row need not emit anything. -/
def atRow (xs : List A) (c : Nat) (one : A → Nat → Option R) (i : Nat) :=
  xs[i / c]?.bind (fun x => one x (i % c))

private theorem filter_eq {f g : Nat → Option R} {xs : List Nat}
    (e : ∀ i ∈ xs, f i = g i) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,e x List.mem_cons_self,
      ih (fun i h => e i (List.mem_cons_of_mem _ h))]

private theorem chunk (r c : Nat) (one : Nat → Nat → Option R) :
    (List.range (r*c)).filterMap (fun i => one (i/c) (i%c)) =
      (List.range r).flatMap (fun j => (List.range c).filterMap (one j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,List.range_add,List.filterMap_append,ih,List.range_succ,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filterMap_map]
    apply congrArg (_ ++ ·)
    apply filter_eq
    intro i hi
    have lt := List.mem_range.mp hi
    simp only [Function.comp_apply]
    rw [Nat.mul_comm r c,Nat.mul_add_div (Nat.zero_lt_of_lt lt),Nat.div_eq_of_lt lt,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

private theorem flatten (xs : List A) (n : Nat) (g : A → List R) (le : xs.length ≤ n) :
    (List.range n).flatMap (fun j => (xs[j]?.map g).getD []) = xs.flatMap g := by
  induction n generalizing xs with
  | zero => simp at le; simp [le]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [List.getElem?_cons_zero,Option.map_some,Option.getD_some,
        List.getElem?_cons_succ,List.flatMap_cons]
      rw [ih _ (Nat.le_of_succ_le_succ le)]

theorem row_eq (xs : List A) (r c : Nat) (one : A → Nat → Option R) (le : xs.length ≤ r) :
    (List.range (r*c)).filterMap (atRow xs c one) =
      xs.flatMap (fun x => (List.range c).filterMap (one x)) := by
  unfold atRow
  rw [chunk r c (fun j k => xs[j]?.bind (fun x => one x k))]
  rw [← flatten xs r (fun x => (List.range c).filterMap (one x)) le]
  congr 1
  funext j
  cases xs[j]? <;> simp

/-- Low H bits select the branch, then J bits for the right row
and J for the left. Only one triple is indexed per offer. -/
def grid (j h : Nat) (xs : List A) (ys : List B) (one : A → B → Nat → Option R) :=
  atRow xs (2^j * 2^h) (fun x => atRow ys (2^h) (one x))

def raw (h : Nat) (xs : List A) (ys : List B) (one : A → B → Nat → Option R) :=
  xs.flatMap (fun x => ys.flatMap (fun y => (List.range (2^h)).filterMap (one x y)))

theorem grid_eq (j h : Nat) (xs : List A) (ys : List B) (one : A → B → Nat → Option R)
    (lx : xs.length ≤ 2^j) (ly : ys.length ≤ 2^j) :
    (List.range (2^(j+(j+h)))).filterMap (grid j h xs ys one) = raw h xs ys one := by
  rw [Nat.pow_add,Nat.pow_add,grid,row_eq _ _ _ _ lx]
  simp only [row_eq _ _ _ _ ly,raw]

theorem grid_collect (j h : Nat) (xs : List A) (ys : List B) (one : A → B → Nat → Option R)
    (lx : xs.length ≤ 2^j) (ly : ys.length ≤ 2^j) (put : R → C → C) (init : C) :
    (block (j+(j+h)) []).foldr (update (grid j h xs ys one) put) init =
      (raw h xs ys one).foldr put init := by
  rw [collect,grid_eq _ _ _ _ _ lx ly]

/-- Suffix invariants such as the numbered solver's Local.2 suffice
even when trials with no result intervene or a table has no rows. -/
theorem grid_space (j h : Nat) (xs : List A) (ys : List B) (one : A → B → Nat → Option R)
    (lx : xs.length ≤ 2^j) (ly : ys.length ≤ 2^j) (put : R → C → C) (init : C)
    (fits : C → Prop) (bound : ∀ i, fits (((raw h xs ys one).drop i).foldr put init))
    (left right : List Word) (eq : block (j+(j+h)) [] = left ++ right) :
    fits (right.foldr (update (grid j h xs ys one) put) init) := by
  obtain ⟨i,e⟩ := pause _ (grid j h xs ys one) put init _ _ eq
  rw [e,grid_eq _ _ _ _ _ lx ly]
  exact bound i

end URMBitRun.Trial

#print axioms URMBitRun.Trial.atRow
#print axioms URMBitRun.Trial.grid
#print axioms URMBitRun.Trial.row_eq
#print axioms URMBitRun.Trial.grid_eq
#print axioms URMBitRun.Trial.grid_collect
#print axioms URMBitRun.Trial.grid_space
