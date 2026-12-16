import HasseMount
import HasseWords

/-! A shared table of fixed-width records on one Boolean stack. The
records lie in order with record zero on top. A unary index selects a
record. Reading copies it to an output stack and restores the table.
Writing replaces it by a word from the same stack. The width is a unary
counter that is restored after every record, and all scratch stacks are
empty again at the exit. Costs are exact. -/
namespace HasseCounting.Stack.Records

inductive Rec
  | tab | idx | wid | cnt | buf | tmp | io
  deriving DecidableEq

def recs (tab idx wid cnt buf tmp io : List Bool) : Store Rec
  | .tab => tab
  | .idx => idx
  | .wid => wid
  | .cnt => cnt
  | .buf => buf
  | .tmp => tmp
  | .io => io

section Updates
variable (a b c d e f g v : List Bool)

@[simp] theorem at_tab : recs a b c d e f g .tab = a := rfl
@[simp] theorem at_idx : recs a b c d e f g .idx = b := rfl
@[simp] theorem at_wid : recs a b c d e f g .wid = c := rfl
@[simp] theorem at_cnt : recs a b c d e f g .cnt = d := rfl
@[simp] theorem at_buf : recs a b c d e f g .buf = e := rfl
@[simp] theorem at_tmp : recs a b c d e f g .tmp = f := rfl
@[simp] theorem at_io : recs a b c d e f g .io = g := rfl

@[simp] theorem set_tab : Function.update (recs a b c d e f g) .tab v = recs v b c d e f g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_idx : Function.update (recs a b c d e f g) .idx v = recs a v c d e f g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_wid : Function.update (recs a b c d e f g) .wid v = recs a b v d e f g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_cnt : Function.update (recs a b c d e f g) .cnt v = recs a b c v e f g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_buf : Function.update (recs a b c d e f g) .buf v = recs a b c d v f g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_tmp : Function.update (recs a b c d e f g) .tmp v = recs a b c d e v g := by
  funext k; cases k <;> simp [Function.update,recs]
@[simp] theorem set_io : Function.update (recs a b c d e f g) .io v = recs a b c d e f v := by
  funext k; cases k <;> simp [Function.update,recs]

end Updates

inductive Phase
  | next | skip | reset | copy | swap | reset2 | rewind | emit

/-- Read (`write = false`) or overwrite (`write = true`) the indexed record. -/
def recordOp (write : Bool) : Routine Rec Phase Unit
  | .next => .take .idx fun
    | some _ => .jump (.inl .skip)
    | none => .jump (.inl (if write then .swap else .copy))
  | .skip => .take .wid fun
    | some _ => .take .tab fun
      | some b => .put .buf b (.put .cnt true (.jump (.inl .skip)))
      | none => .halt
    | none => .jump (.inl .reset)
  | .reset => .take .cnt fun
    | some _ => .put .wid true (.jump (.inl .reset))
    | none => .jump (.inl .next)
  | .copy => .take .wid fun
    | some _ => .take .tab fun
      | some b => .put .buf b (.put .tmp b (.put .cnt true (.jump (.inl .copy))))
      | none => .halt
    | none => .jump (.inl .reset2)
  | .swap => .take .wid fun
    | some _ => .take .tab fun
      | some _ => .take .io fun
        | some b => .put .buf b (.put .cnt true (.jump (.inl .swap)))
        | none => .halt
      | none => .halt
    | none => .jump (.inl .reset2)
  | .reset2 => .take .cnt fun
    | some _ => .put .wid true (.jump (.inl .reset2))
    | none => .jump (.inl .rewind)
  | .rewind => .take .buf fun
    | some b => .put .tab b (.jump (.inl .rewind))
    | none => .jump (if write then .inr () else .inl .emit)
  | .emit => .take .tmp fun
    | some b => .put .io b (.jump (.inl .emit))
    | none => .jump (.inr ())

variable (write : Bool)

theorem skip_trace (r rest i b t o : List Bool) (k : ℕ) :
    Trace (recordOp write).prog (some (.inl .skip))
      (recs (r ++ rest) i (unary r.length) (unary k) b t o)
      (some (.inl .reset)) (recs rest i [] (unary (k+r.length)) (r.reverse ++ b) t o)
      (r.length+1) := by
  induction r generalizing b k with
  | nil =>
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | cons a r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show k+(r.length+1) = k+1+r.length by omega]
    refine .step ?_ (ih (a :: b) (k+1))
    simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

theorem reset_trace (tab i b t o : List Bool) (k m : ℕ) :
    Trace (recordOp write).prog (some (.inl .reset)) (recs tab i (unary k) (unary m) b t o)
      (some (.inl .next)) (recs tab i (unary (k+m)) [] b t o) (m+1) := by
  induction m generalizing k with
  | zero =>
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | succ m ih =>
    rw [show k+(m+1) = k+1+m by omega]
    refine .step ?_ (ih (k+1))
    simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

theorem reset2_trace (tab i b t o : List Bool) (k m : ℕ) :
    Trace (recordOp write).prog (some (.inl .reset2)) (recs tab i (unary k) (unary m) b t o)
      (some (.inl .rewind)) (recs tab i (unary (k+m)) [] b t o) (m+1) := by
  induction m generalizing k with
  | zero =>
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | succ m ih =>
    rw [show k+(m+1) = k+1+m by omega]
    refine .step ?_ (ih (k+1))
    simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

/-- Skip whole records, moving their bits onto the scratch stack. -/
theorem skips_trace (W : ℕ) (rs : List (List Bool)) (hw : ∀ r ∈ rs, r.length = W)
    (rest b t o : List Bool) :
    Trace (recordOp write).prog (some (.inl .next))
      (recs (rs.flatten ++ rest) (unary rs.length) (unary W) [] b t o)
      (some (.inl (if write then .swap else .copy)))
      (recs rest [] (unary W) [] (rs.flatten.reverse ++ b) t o) (rs.length*(2*W+3)+1) := by
  induction rs generalizing b with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,List.flatten_nil,List.reverse_nil,
      List.nil_append]
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | cons r rs ih =>
    have lr : r.length = W := hw r List.mem_cons_self
    have a := skip_trace write r (rs.flatten ++ rest) (unary rs.length) b t o 0
    have c := reset_trace write (rs.flatten ++ rest) (unary rs.length) (r.reverse ++ b) t o 0 W
    have d := ih (fun q h => hw q (List.mem_cons_of_mem _ h)) (r.reverse ++ b)
    rw [lr,Nat.zero_add] at a
    rw [Nat.zero_add] at c
    rw [show unary 0 = [] from rfl] at a c
    have e : (r :: rs).flatten.reverse ++ b = rs.flatten.reverse ++ (r.reverse ++ b) := by
      simp
    rw [e,List.flatten_cons,List.append_assoc,List.length_cons,
      show (rs.length+1)*(2*W+3)+1 = rs.length*(2*W+3)+1+((W+1)+(W+1))+1 by ring]
    refine .step ?_ ((a.append c).append d)
    simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

theorem copy_trace (r rest b t o : List Bool) :
    Trace (recordOp write).prog (some (.inl .copy))
      (recs (r ++ rest) [] (unary r.length) [] b t o)
      (some (.inl .reset2)) (recs rest [] [] (unary r.length) (r.reverse ++ b) (r.reverse ++ t) o)
      (r.length+1) := by
  suffices h : ∀ k, Trace (recordOp write).prog (some (.inl .copy))
      (recs (r ++ rest) [] (unary r.length) (unary k) b t o)
      (some (.inl .reset2))
      (recs rest [] [] (unary (k+r.length)) (r.reverse ++ b) (r.reverse ++ t) o) (r.length+1) by
    simpa [unary] using h 0
  induction r generalizing b t with
  | nil =>
    intro k
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | cons a r ih =>
    intro k
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
      List.singleton_append,List.length_cons,show k+(r.length+1) = k+1+r.length by omega]
    refine .step ?_ (ih (a :: b) (a :: t) (k+1))
    simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

theorem swap_trace (r rest b t new o : List Bool) (h : new.length = r.length) :
    Trace (recordOp write).prog (some (.inl .swap))
      (recs (r ++ rest) [] (unary r.length) [] b t (new ++ o))
      (some (.inl .reset2)) (recs rest [] [] (unary r.length) (new.reverse ++ b) t o)
      (r.length+1) := by
  suffices g : ∀ k, Trace (recordOp write).prog (some (.inl .swap))
      (recs (r ++ rest) [] (unary r.length) (unary k) b t (new ++ o))
      (some (.inl .reset2))
      (recs rest [] [] (unary (k+r.length)) (new.reverse ++ b) t o) (r.length+1) by
    simpa [unary] using g 0
  induction r generalizing b new with
  | nil =>
    have : new = [] := by simpa using h
    subst new
    intro k
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute,unary]
  | cons a r ih =>
    cases new with
    | nil => simp at h
    | cons c new =>
      intro k
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show k+(r.length+1) = k+1+r.length by omega]
      refine .step ?_ (ih (c :: b) new (by simpa using h) (k+1))
      simp [Routine.prog,recordOp,execute,unary,List.replicate_succ]

theorem rewind_trace (tab b t o : List Bool) (w : List Bool) :
    Trace (recordOp write).prog (some (.inl .rewind)) (recs tab [] w [] b t o)
      (some (if write then .inr () else .inl .emit)) (recs (b.reverse ++ tab) [] w [] [] t o)
      (b.length+1) := by
  induction b generalizing tab with
  | nil =>
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute]
  | cons a b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine .step ?_ (ih (a :: tab))
    simp [Routine.prog,recordOp,execute]

theorem emit_trace (tab w t o : List Bool) :
    Trace (recordOp write).prog (some (.inl .emit)) (recs tab [] w [] [] t o)
      (some (.inr ())) (recs tab [] w [] [] [] (t.reverse ++ o)) (t.length+1) := by
  induction t generalizing o with
  | nil =>
    refine .step ?_ .refl
    simp [Routine.prog,recordOp,execute]
  | cons a t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine .step ?_ (ih (a :: o))
    simp [Routine.prog,recordOp,execute]

/-- Cost of reading record `i` at width `W`. -/
def readCost (i W : ℕ) := i*(2*W+3)+1+(W+1)+(W+1)+((i+1)*W+1)+(W+1)

theorem flat_split {rs : List (List Bool)} {i : ℕ} (hi : i < rs.length) :
    rs.flatten = (rs.take i).flatten ++ (rs[i] ++ (rs.drop (i+1)).flatten) := by
  have e : rs = rs.take i ++ rs[i] :: rs.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  calc rs.flatten = (rs.take i ++ rs[i] :: rs.drop (i+1)).flatten := by rw [← e]
    _ = _ := by rw [List.flatten_append,List.flatten_cons]

theorem prefix_length (W : ℕ) (pre : List (List Bool)) (ht : ∀ r ∈ pre, r.length = W) :
    pre.flatten.length = pre.length*W := by
  induction pre with
  | nil => simp
  | cons r pre ih =>
    rw [List.flatten_cons,List.length_append,ht r List.mem_cons_self,
      ih (fun q h => ht q (List.mem_cons_of_mem _ h)),List.length_cons]
    ring

/-- Read record `i`: its bits are pushed on the output stack, the table,
the width and every scratch stack are restored, and the index is consumed. -/
theorem read_trace (W : ℕ) (rs : List (List Bool)) (hw : ∀ r ∈ rs, r.length = W)
    (i : ℕ) (hi : i < rs.length) (o : List Bool) :
    Trace (recordOp false).prog (some (.inl .next))
      (recs rs.flatten (unary i) (unary W) [] [] [] o)
      (some (.inr ())) (recs rs.flatten [] (unary W) [] [] [] (rs[i] ++ o)) (readCost i W) := by
  have lt : (rs.take i).length = i := by simp [Nat.min_eq_left hi.le]
  have lr : rs[i].length = W := hw _ (List.getElem_mem hi)
  have ht : ∀ r ∈ rs.take i, r.length = W := fun r h => hw r (List.mem_of_mem_take h)
  have lp := prefix_length W (rs.take i) ht
  rw [flat_split hi]
  generalize rs.take i = pre at lt ht lp
  generalize rs.drop (i+1) = post
  generalize rs[i] = r at lr
  have a := skips_trace false W pre ht (r ++ post.flatten) [] [] o
  rw [lt] at a
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at a
  have b := copy_trace false r post.flatten pre.flatten.reverse [] o
  rw [lr,List.append_nil] at b
  have c := reset2_trace false post.flatten [] (r.reverse ++ pre.flatten.reverse) r.reverse o 0 W
  rw [Nat.zero_add,show unary 0 = [] from rfl] at c
  have d := rewind_trace false post.flatten (r.reverse ++ pre.flatten.reverse) r.reverse o (unary W)
  simp only [Bool.false_eq_true,ite_false] at d
  have rev : (r.reverse ++ pre.flatten.reverse).reverse ++ post.flatten =
      pre.flatten ++ (r ++ post.flatten) := by simp
  have len : (r.reverse ++ pre.flatten.reverse).length = (i+1)*W := by
    simp only [List.length_append,List.length_reverse,lr,lp,lt]
    ring
  rw [rev,len] at d
  have e := emit_trace false (pre.flatten ++ (r ++ post.flatten)) (unary W) r.reverse o
  rw [List.reverse_reverse,List.length_reverse,lr] at e
  have h := (((a.append b).append c).append d).append e
  rw [show W+1+((i+1)*W+1+(W+1+(W+1+(i*(2*W+3)+1)))) = readCost i W by
    unfold readCost; ring] at h
  exact h

/-- Cost of overwriting record `i` at width `W`. -/
def writeCost (i W : ℕ) := i*(2*W+3)+1+(W+1)+(W+1)+((i+1)*W+1)

/-- Overwrite record `i` with a word of the same width taken from the
input stack. The width and every scratch stack are restored. -/
theorem write_trace (W : ℕ) (rs : List (List Bool)) (hw : ∀ r ∈ rs, r.length = W)
    (i : ℕ) (hi : i < rs.length) (new o : List Bool) (hn : new.length = W) :
    Trace (recordOp true).prog (some (.inl .next))
      (recs rs.flatten (unary i) (unary W) [] [] [] (new ++ o))
      (some (.inr ())) (recs (rs.set i new).flatten [] (unary W) [] [] [] o) (writeCost i W) := by
  have lt : (rs.take i).length = i := by simp [Nat.min_eq_left hi.le]
  have lr : rs[i].length = W := hw _ (List.getElem_mem hi)
  have ht : ∀ r ∈ rs.take i, r.length = W := fun r h => hw r (List.mem_of_mem_take h)
  have lp := prefix_length W (rs.take i) ht
  have setEq : (rs.set i new).flatten = (rs.take i).flatten ++ (new ++ (rs.drop (i+1)).flatten) := by
    rw [List.set_eq_take_append_cons_drop]
    simp [hi]
  rw [flat_split hi,setEq]
  generalize rs.take i = pre at lt ht lp
  generalize rs.drop (i+1) = post
  generalize rs[i] = r at lr
  have a := skips_trace true W pre ht (r ++ post.flatten) [] [] (new ++ o)
  rw [lt] at a
  simp only [ite_true,List.append_nil] at a
  have b := swap_trace true r post.flatten pre.flatten.reverse [] new o (by rw [hn,lr])
  rw [lr] at b
  have c := reset2_trace true post.flatten [] (new.reverse ++ pre.flatten.reverse) [] o 0 W
  rw [Nat.zero_add,show unary 0 = [] from rfl] at c
  have d := rewind_trace true post.flatten (new.reverse ++ pre.flatten.reverse) [] o (unary W)
  simp only [ite_true] at d
  have rev : (new.reverse ++ pre.flatten.reverse).reverse ++ post.flatten =
      pre.flatten ++ (new ++ post.flatten) := by simp
  have len : (new.reverse ++ pre.flatten.reverse).length = (i+1)*W := by
    simp only [List.length_append,List.length_reverse,hn,lp,lt]
    ring
  rw [rev,len] at d
  have h := ((a.append b).append c).append d
  rw [show (i+1)*W+1+(W+1+(W+1+(i*(2*W+3)+1))) = writeCost i W by unfold writeCost; ring] at h
  exact h

end HasseCounting.Stack.Records
