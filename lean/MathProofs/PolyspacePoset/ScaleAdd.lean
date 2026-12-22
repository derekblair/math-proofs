import MathProofs.PolyspacePoset.DivideRecovery

/-! Fixed-width addition for scaling the signed-stream result.
Stacks zero and two hold the addend and accumulator, three and
four hold their reversed words, and five carries the carry bit. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def plusBit (x y c : Bool) := digit (x.toNat+y.toNat+c.toNat)
def carryBit (x y c : Bool) := decide (2 ≤ x.toNat+y.toNat+c.toNat)

def addBit := fork (high 0) fun x => fork (high 2) fun y => fork (high 5) fun c =>
  .seq (action .pop .keep .pop (.push x) (.push (plusBit x y c)) .pop .keep)
    (action .keep .keep .keep .keep .keep (.push (carryBit x y c)) .keep)

theorem add_bit (u v r q t w a : Strip) (x y c : Bool) :
    Runs addBit (desk (x::u) v (y::r) q t (c::w) a)
      (desk u v r (x::q) (plusBit x y c::t) (carryBit x y c::w) a) 5 := by
  unfold addBit
  refine fork_run (k := 4) x rfl ?_
  refine fork_run (k := 3) y rfl ?_
  refine fork_run (k := 2) c rfl ?_
  exact Runs.seq (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _) (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem addition_bits (d x y : ℕ) (c : Bool) :
    binary (d+1) (x+y+c.toNat) = plusBit (digit x) (digit y) c ::
      binary d (x/2+y/2+(carryBit (digit x) (digit y) c).toNat) := by
  rw [binary]
  have h : c.toNat ≤ 1 := by cases c <;> decide
  simp only [plusBit,carryBit,digit_val]
  unfold digit
  congr 2
  · apply propext; omega
  · by_cases g : 2 ≤ x%2+y%2+c.toNat
    · rw [decide_eq_true g,Bool.toNat_true]; omega
    · rw [decide_eq_false g,Bool.toNat_false]; omega

def addLoop := Prog.loop (live 0) addBit
def addPass := Prog.seq addLoop (action .keep .keep .keep .keep .keep .pop .keep)

theorem add_pass (d x y : ℕ) (c : Bool) (v q t w a : Strip) :
    Runs addPass (desk (binary d x) v (binary d y) q t (c::w) a)
      (desk [] v [] ((binary d x).reverse++q) ((binary d (x+y+c.toNat)).reverse++t) w a)
      (6*d+2) := by
  suffices r : ∃ b, Runs addLoop (desk (binary d x) v (binary d y) q t (c::w) a)
      (desk [] v [] ((binary d x).reverse++q) ((binary d (x+y+c.toNat)).reverse++t) (b::w) a)
      (6*d+1) by
    obtain ⟨b,h⟩ := r
    exact Runs.seq (b := 1) h (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  induction d generalizing x y c q t with
  | zero => exact ⟨c,Runs.exitLoop rfl⟩
  | succ d ih =>
    obtain ⟨b,h⟩ := ih (x/2) (y/2) (carryBit (digit x) (digit y) c)
      (digit x::q) (plusBit (digit x) (digit y) c::t)
    rw [addition_bits,binary,binary,List.reverse_cons,List.reverse_cons,
      List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
      show 6*(d+1)+1 = 1+5+(6*d+1) by omega]
    exact ⟨b,Runs.again rfl (add_bit _ _ _ _ _ _ _ _ _ _) h⟩

def turnPair := Prog.loop (live 3) (.seq
  (.atom ⟨.cell 3,fun x => {update := edits (.push (x.getD false)) .keep .keep .pop .keep .keep}⟩)
  (.atom ⟨.cell 4,fun y => {update := edits .keep .keep (.push (y.getD false)) .keep .pop .keep}⟩))

theorem turn_pair (u v r q t w a : Strip) (e : q.length = t.length) :
    Runs turnPair (desk u v r q t w a) (desk (q.reverse++u) v (t.reverse++r) [] [] w a)
      (3*q.length+1) := by
  induction q generalizing t u r with
  | nil => cases t with
    | nil => exact Runs.exitLoop rfl
    | cons => simp at e
  | cons x q ih =>
    cases t with
    | nil => simp at e
    | cons y t =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append,List.length_cons,
        show 3*(q.length+1)+1 = 1+(1+1)+(3*q.length+1) by omega]
      refine Runs.again rfl (Runs.seq (Runs.one (t := desk (x::u) v r q (y::t) w a) ?_)
        (Runs.one ?_)) (ih (x::u) (y::r) t (by simpa using e))
      all_goals simp only [Rule.act,Change.act,desk,apply_edits]; rfl

end Division

end PolyspacePoset.Store.Physical.Builder
