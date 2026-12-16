import MathProofs.PolyspacePoset.BaseCode

/-! Branches are selected by formula programs on the input prefix.
The selected continuation may overwrite the accumulator, so its base
can be strictly below the temporary decision bit. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b i k t s : ℕ} {p : Machine.Matrix n} {v : Bool} {m : Memory}
  {α : Type} {xs : List Bool}

def dispatch (i : ℕ) (f : Formula) (x y : Code) :=
  Code.seq (f.emit i) (.branch i x y)

theorem dispatch_ok {f : Formula} {x y : Code}
    (h : Bus i k f) (base : b ≤ i) (space : i+k ≤ b+s)
    (g : ∀ r, Agree i m r → Returns r b xs t s (run (if f.eval m then x else y) r)) :
    Returns m b xs (k+1+t) s (run (dispatch i f x y) m) := by
  have u := (f.emitted h.1 m).weaken h.2 h.2
  have c := g _ u.pre
  have e := Holds.bit.mp u.out
  have hi := f.positive.trans_le h.2
  cases z : f.eval m <;> simp only [dispatch,run,e,z,Bool.false_eq_true,ite_false,ite_true] at c ⊢
  all_goals
    have w := u.steps
    have v := u.extent
    exact ⟨(u.pre.less base).trans c.pre,c.out,c.size,
      (Nat.add_le_add w (Nat.add_le_add_left c.steps 1)).trans (by omega),
      max_le (v.trans space) (max_le (by omega) c.extent)⟩

def chooseList (i : ℕ) (f : α → Formula) : List α → (List α → Code) → Code
  | [],k => k []
  | z::zs,k => dispatch i (f z) (chooseList i f zs (fun ys => k (z::ys))) (chooseList i f zs k)

theorem choice_ok {f : α → Formula} {c : α → Bool} (ys : List α)
    (h : ∀ z ∈ ys, Bus i k (f z)) (v : ∀ z ∈ ys, (f z).eval m = c z)
    (base : b ≤ i) (space : i+k ≤ b+s) (next : List α → Code)
    (g : ∀ r, Agree i m r → Returns r b xs t s (run (next (ys.filter c)) r)) :
    Returns m b xs (ys.length*(k+1)+t) s (run (chooseList i f ys next) m) := by
  induction ys generalizing m next with
  | nil =>
    simpa only [List.length_nil,zero_mul,zero_add,chooseList,List.filter_nil] using g m (Agree.refl i m)
  | cons z zs ih =>
    have rest := fun x (hx : x ∈ zs) => h x (List.mem_cons_of_mem z hx)
    rw [chooseList,List.length_cons,Nat.succ_mul zs.length,Nat.add_comm (zs.length*(k+1)),
      Nat.add_assoc]
    apply dispatch_ok (h z List.mem_cons_self) base space
    intro r e
    have ok : ∀ x ∈ zs, (f x).eval r = c x := fun x hx =>
      ((f x).agrees e (rest x hx).1).symm.trans (v x (List.mem_cons_of_mem z hx))
    rw [v z List.mem_cons_self]
    cases u : c z
    · exact ih rest ok next (fun w a => by simpa [u] using g w (e.trans a))
    · exact ih rest ok (fun l => next (z::l)) (fun w a => by simpa [u] using g w (e.trans a))

def earlyWire (v : Bool) (r : List (Point p)) (x : Point p) :=
  allBits (fun y => .neg (.bit (axis v y x))) r

def choiceSize (n : ℕ) := n*4+1
def choiceFee (n : ℕ) := n*(choiceSize n+1)

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

theorem before_code (pm : Reads v m p) (size : n*n ≤ i)
    (r o : List (Point p)) (lr : r.length ≤ n) (lo : o.length ≤ n)
    (base : b ≤ i) (space : i+choiceSize n ≤ b+s) (next : List (Point p) → Code)
    (g : ∀ z, Agree i m z → Returns z b xs t s (run (next (before r o)) z)) :
    Returns m b xs (choiceFee n+t) s (run (chooseList i (earlyWire v r) o next) m) := by
  have h (x : Point p) : Bus i (choiceSize n) (earlyWire v r x) :=
    (all_bus r (fun y => .neg (.bit (axis v y x)))
      (fun y _ => (Bus.bit ((axis_lt v y x).trans_le size)).neg)).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right 4 lr) _)
  let c := fun x : Point p => r.all fun y => decide (¬y < x)
  have e (x : Point p) : (earlyWire v r x).eval m = c x := by
    apply Bool.eq_iff_iff.mpr
    unfold Reads at pm
    simp only [earlyWire,eval_all,Formula.eval,Bool.not_eq_true',← Bool.not_eq_true,pm,c,
      List.all_eq_true,decide_eq_true_eq]
  exact (choice_ok (c := c) o (fun x _ => h x) (fun x _ => e x) base space next g).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ lo) _) le_rfl

omit [DecidableLT (Point p)] in
theorem input_agree (pm : Reads v m p) {r : Memory} (h : Agree b m r) (size : n*n ≤ b) :
    Reads v r p := fun x y => by
      rw [← h _ ((axis_lt v x y).trans_le size)]
      exact pm x y

end PolyspacePoset.Store
