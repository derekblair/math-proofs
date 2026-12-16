import MathProofs.PolyspacePoset.ScaleLoop

/-! Save the scaled numerator in reverse order. The same
scan counts out the zero bits for the new word. Its least
significant bit is then replaced by one. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def saveWord := Prog.loop (live 0) (.atom ⟨.cell 0,fun b =>
  {update := edits .pop (.push (b.getD false)) .keep (.push false) .keep .keep}⟩)

theorem save_word (u v q w a : Strip) :
    Runs saveWord (desk u v [] q [] w a)
      (desk [] (u.reverse++v) [] (List.replicate u.length false++q) [] w a)
      (2*u.length+1) := by
  induction u generalizing v q with
  | nil => exact Runs.exitLoop rfl
  | cons x u ih =>
    rw [List.length_cons,List.replicate_succ',List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,show 2*(u.length+1)+1 = 1+1+(2*u.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (x::v) (false::q))
    simp only [Rule.act,Change.act,desk,apply_edits]
    rfl

def makeOne := Prog.seq saveWord (.seq (action .keep .keep .keep .pop .keep .keep .pop)
  (.seq receive (action (.push true) .keep .keep .keep .keep .keep .keep)))

theorem blank_bits (d : ℕ) : binary d 0 = List.replicate d false := by
  induction d with
  | zero => rfl
  | succ d ih => rw [binary,List.replicate_succ,show 0/2 = 0 from rfl,ih]; rfl

theorem make_one (d x : ℕ) (w a : Strip) :
    Runs makeOne (desk (binary (d+1) x) [] [] [] [] w (false::a))
      (desk (binary (d+1) 1) (binary (d+1) x).reverse [] [] [] w a) (4*d+6) := by
  have h := save_word (binary (d+1) x) [] [] w (false::a)
  rw [binary_size,List.replicate_succ,List.append_nil,List.append_nil] at h
  have r := receive_run (List.replicate d false) [] (binary (d+1) x).reverse [] [] w a
  rw [List.reverse_replicate,List.append_nil,List.length_replicate] at r
  have endOne : binary (d+1) 1 = true::List.replicate d false := by
    rw [binary,show 1/2 = 0 from rfl,blank_bits]; rfl
  rw [endOne]
  rw [show 4*d+6 = 2*(d+1)+1+(1+(2*d+1+1)) by omega]
  exact Runs.seq h (Runs.seq (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (Runs.seq r (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)))

def clearCount := Prog.seq (changeCount .keep .pop)
  (.loop (live 5) (changeCount .pop .keep))

theorem clear_count (n : ℕ) (u v a : Strip) :
    Runs clearCount (desk u v [] [] [] (dimension n) (false::a))
      (desk u v [] [] [] [] a) (2*n+2) := by
  suffices h : Runs (.loop (live 5) (changeCount .pop .keep))
      (desk u v [] [] [] (dimension n) a) (desk u v [] [] [] [] a) (2*n+1) by
    rw [show 2*n+2 = 1+(2*n+1) by omega]
    exact Runs.seq (count_step _ _ _ _ _ _) h
  induction n with
  | zero => exact Runs.exitLoop rfl
  | succ n ih =>
    rw [dimension,List.replicate_succ,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Runs.again rfl (count_step _ _ _ _ _ _) ih

def twiceWord := Prog.seq (changeCount .keep .pop)
  (.seq (changeCount .keep (.push false)) (.seq (changeCount .keep (.push true))
    (.seq multiply (.seq (changeCount .keep .pop) (changeCount .keep .pop)))))

def timesTwo := Prog.seq (.loop highDim twiceWord) (changeCount .keep .pop)
def doubleTime (d k : ℕ) := k*(factorTime d 1+6)+2

theorem double_run (d x k : ℕ) (v : Strip) :
    Runs timesTwo (desk (binary d x) v [] [] [] [] (putNat k))
      (desk (binary d (2^k*x)) v [] [] [] [] []) (doubleTime d k) := by
  suffices h : Runs (.loop highDim twiceWord) (desk (binary d x) v [] [] [] [] (putNat k))
      (desk (binary d (2^k*x)) v [] [] [] [] [false]) (k*(factorTime d 1+6)+1) from
    Runs.seq (b := 1) h (count_step _ _ _ _ _ _)
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_mul,Nat.zero_mul]
    exact Runs.exitLoop rfl
  | succ k ih =>
    rw [put_succ,pow_succ,mul_assoc,Nat.succ_mul k]
    have m := multiply_run d x 1 v [] (putNat k) rfl
    refine Runs.more (Runs.again rfl (Runs.seq (count_step _ _ _ _ _ _) (Runs.seq
      (count_step _ _ _ _ _ _) (Runs.seq (count_step _ _ _ _ _ _) (Runs.seq m
      (Runs.seq (count_step _ _ _ _ _ _) (count_step _ _ _ _ _ _)))))) (ih (2*x))) ?_
    omega

end Division

end PolyspacePoset.Store.Physical.Builder
