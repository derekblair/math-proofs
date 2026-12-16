import MathProofs.PolyspacePoset.ScaleLoad

/-! External interface for postprocessing. Start with unary n,
two delimited fields k and h and one high-bit-first stream word.
The first pass reverses the parameter order and loads the word
into an initially empty bank. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def inlet (a q u w : Strip) : File := ⟨a,q,six u [] [] [] [] w,[]⟩

def saveSize := Prog.loop highDim (changeCount (.push true) .pop)

theorem save_size (n : ℕ) (q w : Strip) :
    Runs saveSize (inlet (dimension n) q [] w) (inlet [] q [] (dimension n++w))
      (2*n+1) := by
  induction n generalizing w with
  | zero => exact Runs.exitLoop rfl
  | succ n ih =>
    have e : dimension (n+1)++w = dimension n++true::w := by
      rw [dimension,List.replicate_succ',List.append_assoc]; rfl
    rw [e,dimension,List.replicate_succ,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (true::w))
    simp only [Rule.act,Change.act,inlet,apply_edits]; rfl

def inputField := Prog.seq
  (.loop ⟨.input,fun v => v.getD false⟩ (.atom ⟨.input,fun _ =>
    {dim := .push true,consume := true,update := edits .keep .keep .keep .keep .keep .keep}⟩))
  (.atom ⟨.input,fun _ =>
    {dim := .push false,consume := true,update := edits .keep .keep .keep .keep .keep .keep}⟩)

theorem input_field (i : ℕ) (a q w : Strip) :
    Runs inputField (inlet a (putNat i++q) [] w)
      (inlet (false::(dimension i++a)) q [] w) (2*i+2) := by
  let body := Prog.atom ⟨.input,fun _ =>
    {dim := .push true,consume := true,update := edits .keep .keep .keep .keep .keep .keep}⟩
  suffices h : Runs (.loop ⟨.input,fun v => v.getD false⟩ body)
      (inlet a (putNat i++q) [] w) (inlet (dimension i++a) (false::q) [] w) (2*i+1) by
    refine Runs.seq (b := 1) h (Runs.one ?_)
    simp only [Rule.act,Change.act,inlet,apply_edits]; rfl
  induction i generalizing a with
  | zero => exact Runs.exitLoop rfl
  | succ i ih =>
    rw [put_succ,List.cons_append,dimension,List.replicate_succ',List.append_assoc,
      List.singleton_append,show 2*(i+1)+1 = 1+1+(2*i+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (true::a))
    simp only [Rule.act,Change.act,inlet,apply_edits]; rfl

theorem load_word (q u a w : Strip) :
    Runs load (inlet a q u w) (desk (q.reverse++u) [] [] [] [] w a) (2*q.length+1) := by
  induction q generalizing u with
  | nil => exact Runs.exitLoop rfl
  | cons x q ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(q.length+1)+1 = 1+1+(2*q.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (x::u))
    simp only [Rule.act,Change.act,inlet,apply_edits]; rfl

def streamInput (d h k x : ℕ) := putNat k ++ (putNat h ++ (binary (d+1) x).reverse)

def prepare := Prog.seq saveSize (.seq (changeCount .keep (.push false))
  (.seq inputField (.seq inputField (.seq load refill))))

def prepareTime (d n h k : ℕ) := 4*n+2*k+2*h+2*d+10

theorem prepare_run (d n h k x : ℕ) :
    Runs prepare (inlet (dimension n) (streamInput d h k x) [] [])
      (incoming d n h k x) (prepareTime d n h k) := by
  let q := (binary (d+1) x).reverse
  have r := save_size n (streamInput d h k x) []
  have a : Runs (changeCount .keep (.push false))
      (inlet [] (streamInput d h k x) [] (dimension n++[]))
      (inlet [false] (streamInput d h k x) [] (dimension n++[])) 1 := by
    apply Runs.one
    simp only [Rule.act,Change.act,inlet,apply_edits]; rfl
  have e := Runs.seq r (Runs.seq a (Runs.seq (input_field k _ (putNat h++q) _)
    (Runs.seq (input_field h _ q _) (Runs.seq (load_word q [] _ _) (refill_run n _ _ [] _ rfl)))))
  have f : dimension n ++ false::(dimension h++false::(dimension k++[false])) = params n h k := by
    simp [params,dimension,putNat]
  simp only [q,List.reverse_reverse,List.append_nil,List.length_reverse,binary_size,f] at e
  exact e.more (by unfold prepareTime; omega)

end Division

end PolyspacePoset.Store.Physical.Builder
