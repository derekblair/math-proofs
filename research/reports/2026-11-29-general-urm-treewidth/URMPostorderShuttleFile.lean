import URMPostorderShuttleRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

variable {p b : ℕ}

/-- The occupancy bit precedes the name in each row. -/
def file (a : Fin b → Entry p) := (List.ofFn a).flatMap field

theorem file_cons (a : Fin (b+1) → Entry p) :
    file a = field (a 0) ++ file (fun i : Fin b => a i.succ) := by
  rw [file,List.ofFn_succ,List.flatMap_cons]
  rfl

theorem file_length (a : Fin b → Entry p) : (file a).length = b*(1+p) := by
  induction b with
  | zero => simp [file]
  | succ b ih =>
    rw [file_cons,List.length_append,field,List.length_cons,word_len,ih,Nat.succ_mul]
    omega

def marks (b k j : ℕ) := List.ofFn fun i : Fin b => decide (k = j+i.val)

theorem marks_cons (b k j : ℕ) :
    marks (b+1) k j = decide (k = j) :: marks b k (j+1) := by
  rw [marks,List.ofFn_succ,marks]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

theorem rows_run (m : Mode) (a u : Fin b → Entry p) (x : BitVec p) (k j : ℕ)
    (ok : ∀ i, matchPin m (a i) x (decide (k < j+i.val)) = decide (k = j+i.val))
    (out : ∀ i, update m (decide (k = j+i.val)) (a i) x = u i)
    (r h : List Bool) (z : Reg) :
    ∃ t v, run m (rows p b) (port (file a) (word x) r h (decide (k < j)) z) =
      some (port [] (word x) ((file u).reverse ++ r) ((marks b k j).reverse ++ h) t v) := by
  induction b generalizing j r h z with
  | zero => exact ⟨_,z,rfl⟩
  | succ b ih =>
    have head : matchPin m (a 0) x (decide (k < j)) = decide (k = j) := ok 0
    have first : update m (decide (k = j)) (a 0) x = u 0 := out 0
    have next : (decide (k < j) || decide (k = j)) = decide (k < j+1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
    obtain ⟨v,hv⟩ := row_run m (a 0) x (file fun i : Fin b => a i.succ) r h
      (decide (k < j)) z
    rw [head,first,next] at hv
    have add (i : Fin b) : j+1+i.val = j+i.succ.val := by simp; omega
    obtain ⟨t,w,hw⟩ := ih (fun i => a i.succ) (fun i => u i.succ) (j+1)
      (fun i => by simpa only [add] using ok i.succ) (fun i => by simpa only [add] using out i.succ)
      ((field (u 0)).reverse ++ r) (decide (k = j) :: h) v
    refine ⟨t,w,?_⟩
    rw [rows,file_cons,file_cons,append_run,hv,Option.bind_some,marks_cons]
    simpa only [List.reverse_append,List.append_assoc,List.reverse_cons,List.cons_append,
      List.nil_append] using hw


def start (xs : List Bool) (x : BitVec p) : State :=
  port xs (word x) [] [] false (false,true,false)

/-- The caller receives the rewritten file, one mark per slot and the
original query. Both temporary stacks and both return stacks are empty. -/
theorem sweep (m : Mode) (a u : Fin b → Entry p) (x : BitVec p) (k : Fin b)
    (ok : ∀ i, matchPin m (a i) x (decide (k < i)) = decide (k = i))
    (out : ∀ i, update m (decide (k = i)) (a i) x = u i) :
    ∃ t v, run m (code p b) (start (file a) x) =
      some {port (file u) (word x) [] [] t v with pins := marks b k.val 0} := by
  obtain ⟨t,v,h⟩ := rows_run m a u x k.val 0
    (fun i => by rw [Nat.zero_add]; simpa only [Fin.lt_def,Fin.ext_iff] using ok i)
    (fun i => by rw [Nat.zero_add]; simpa only [Fin.ext_iff] using out i)
    [] [] (false,true,false)
  simp only [Nat.not_lt_zero,decide_false,List.append_nil] at h
  have back := rewind_run m (file u).reverse (port [] (word x) [] (marks b k.val 0).reverse t v)
  have turn := turn_run m (marks b k.val 0).reverse (port (file u) (word x) [] [] t v)
  have sz : (marks b k.val 0).length = b := List.length_ofFn
  simp only [port,List.length_reverse,file_length,List.reverse_reverse,List.append_nil,sz]
    at back turn
  refine ⟨t,v,?_⟩
  rw [code,start,append_run,append_run,h,Option.bind_some]
  unfold port
  rw [back,Option.bind_some,turn]

def workspace (p b : ℕ) := b*(1+p) + p + 6 + 3*(b*(4*p+6))

theorem sweep_space (m : Mode) (a : Fin b → Entry p) (x : BitVec p)
    {xs ys : List Op} {s : State} (split : code p b = xs ++ ys)
    (h : run m xs (start (file a) x) = some s) :
    cells s + 3*ys.length ≤ workspace p b := by
  have bound := prefix_cells h ys
  rw [← split,clocks] at bound
  simpa only [workspace,cells,start,port,file_length,word_len,List.length_nil,mul_zero,
    Nat.add_zero] using bound

theorem location {k : ℕ} (h : k < b) : (marks b k 0).idxOf true = k := by
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    rw [marks_cons]
    cases k with
    | zero => simp
    | succ k =>
      have tail : marks b (k+1) (0+1) = marks b k 0 := by
        unfold marks
        simp [Nat.add_comm 1]
      rw [tail,List.idxOf_cons_ne _ (by simp),ih (by omega)]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.file_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.file_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.marks_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.rows_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.sweep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.sweep_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.location
