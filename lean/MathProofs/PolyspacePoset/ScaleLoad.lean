import MathProofs.PolyspacePoset.ScaleSetup

/-! Transfer both computed words into the restoring divider.
The numerator has one spare high bit. Its remaining width
determines the initial zero remainder. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def moveDivisor := Prog.loop (live 0) (.atom ⟨.cell 0,fun b =>
  {update := edits .pop .keep .keep .keep (.push (b.getD false)) .keep}⟩)
def moveDividend := Prog.loop (live 1) (.atom ⟨.cell 1,fun b =>
  {update := edits .keep .pop (.push false) (.push (b.getD false)) .keep .keep}⟩)

theorem move_divisor (u v t : Strip) :
    Runs moveDivisor (desk u v [] [] t [] []) (desk [] v [] [] (u.reverse++t) [] [])
      (2*u.length+1) := by
  induction u generalizing t with
  | nil => exact Runs.exitLoop rfl
  | cons x u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(u.length+1)+1 = 1+1+(2*u.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (x::t))
    simp only [Rule.act,Change.act,desk,apply_edits]
    rfl

theorem move_dividend (v r q t : Strip) :
    Runs moveDividend (desk [] v r q t [] [])
      (desk [] [] (List.replicate v.length false++r) (v.reverse++q) t [] [])
      (2*v.length+1) := by
  induction v generalizing r q with
  | nil => exact Runs.exitLoop rfl
  | cons x v ih =>
    rw [List.length_cons,List.replicate_succ',List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,show 2*(v.length+1)+1 = 1+1+(2*v.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (false::r) (x::q))
    simp only [Rule.act,Change.act,desk,apply_edits]
    rfl

theorem high_tail (d x : ℕ) : (binary (d+1) x).reverse.tail = (binary d x).reverse := by
  suffices h : ∃ b, (binary (d+1) x).reverse = b::(binary d x).reverse by
    obtain ⟨b,e⟩ := h
    rw [e]; rfl
  induction d generalizing x with
  | zero => exact ⟨digit x,rfl⟩
  | succ d ih =>
    obtain ⟨b,h⟩ := ih (x/2)
    exact ⟨b,by rw [binary,List.reverse_cons,h,show binary (d+1) x = digit x::binary d (x/2) from rfl,List.reverse_cons]; rfl⟩

def arrange := Prog.seq (action .keep .pop .keep .keep .keep .keep .keep)
  (.seq moveDivisor (.seq moveDividend (.seq receive returnDivisor)))

theorem arrange_run (d x y : ℕ) :
    Runs arrange (desk (binary (d+1) y) (binary (d+1) x).reverse [] [] [] [] [])
      (frame d y 0 (binary d x).reverse [] []) (8*d+9) := by
  have h := action_run (binary (d+1) y) (binary (d+1) x).reverse [] [] [] [] []
    .keep .pop .keep .keep .keep .keep .keep
  simp only [Edit.apply,high_tail] at h
  have r := Runs.seq h (Runs.seq (move_divisor _ _ _)
    (Runs.seq (move_dividend _ _ _ _) (Runs.seq (receive_run _ _ _ _ _ _ _)
      (return_divisor _ _ _ _ _ _ _))))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,binary_size,← blank_bits] at r
  exact r.more (by omega)

def params (n h k : ℕ) := putNat n ++ (putNat h ++ putNat k)
def incoming (d n h k x : ℕ) := desk (binary (d+1) x) [] [] [] [] [] (params n h k)

def scale := Prog.seq factorialLoop (.seq makeOne (.seq powerLoop
  (.seq clearCount (.seq timesTwo arrange))))

def scaleTime (d n h k : ℕ) := factorialTime (d+1) n + (4*d+6+
  (powerTime (d+1) n h + (2*n+2+(doubleTime (d+1) k+(8*d+9)))))

theorem scale_run (d n h k x : ℕ) :
    Runs scale (incoming d n h k x)
      (frame d (2^k*n.factorial^h) 0 (binary d (n.factorial*x)).reverse [] [])
      (scaleTime d n h k) := by
  have f := factorial_run (d+1) n x [] [] (putNat h++putNat k)
  rw [List.append_nil] at f
  have p := power_run (d+1) n 1 h (binary (d+1) (n.factorial*x)).reverse (putNat k)
  rw [mul_one] at p
  exact Runs.seq f (Runs.seq (make_one _ _ _ _) (Runs.seq p (Runs.seq (clear_count _ _ _ _)
    (Runs.seq (double_run _ _ _ _) (arrange_run _ _ _)))))

end Division

end PolyspacePoset.Store.Physical.Builder
