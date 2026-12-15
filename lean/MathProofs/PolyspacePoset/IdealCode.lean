import MathProofs.PolyspacePoset.Tally

/-! Read the candidate and core masks, check the candidate's size,
inclusion and downward closure, and return one decision bit. -/
namespace PolyspacePoset.Store
open Machine Finset

variable {n a b l q t k : ℕ} {p : Machine.Matrix n} {m : Memory}
  {Q L : Finset (Point p)}

theorem unary_length (h : k ≤ n) : (unary n k).length = n := by
  simp [unary]; omega

theorem unary_bit (h : Holds m a (unary n k)) (hk : k ≤ n)
    {j : ℕ} (hj : j < n) : m (a+j) = true ↔ j < k := by
  rw [h j (by rwa [unary_length hk])]
  unfold unary
  by_cases g : j < k
  · rw [List.getElem_append_left (by simpa using g),List.getElem_replicate]
    exact iff_of_true rfl g
  · rw [List.getElem_append_right (by simp; omega),List.getElem_replicate]
    simp [g]

def reached (a n : ℕ) : ℕ → Formula
  | 0 => .const true
  | j+1 => if j < n then .bit (a+j) else .const false

theorem reached_ok (h : Holds m a (unary n k)) (hk : k ≤ n) (j : ℕ) :
    (reached a n j).eval m = true ↔ j ≤ k := by
  cases j with
  | zero => exact iff_of_true rfl (Nat.zero_le _)
  | succ j =>
    rw [reached]
    split
    next g => exact unary_bit h hk g
    next => simp only [Formula.eval,Bool.false_eq_true,false_iff]; omega

theorem reached_bus (h : a+n ≤ b) (j : ℕ) : Bus b 1 (reached a n j) := by
  cases j with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ j =>
    rw [reached]
    split
    · exact Bus.bit (by omega)
    · exact ⟨Nat.zero_le _,le_rfl⟩

def impliesBit (f g : Formula) := Formula.nand f (.neg g)

theorem implies_eval (f g : Formula) :
    (impliesBit f g).eval m = true ↔ (f.eval m = true → g.eval m = true) := by
  simp only [impliesBit,Formula.eval]
  cases f.eval m <;> cases g.eval m <;> decide

theorem Bus.imp {f g : Formula} (h : Bus b t f) (r : Bus b k g) :
    Bus b (t+(k+1)+1) (impliesBit f g) := h.nand r.neg

def lower (q l : ℕ) (i : Fin n) :=
  impliesBit (.bit (l+i.val)) (.conj (.bit (q+i.val))
    (allBits (fun j => impliesBit (.conj (.bit (q+j.val)) (.bit (addr j i)))
      (.bit (l+j.val))) (List.finRange n)))

def valid (n q l a d : ℕ) :=
  Formula.conj (.conj (reached a n d) (.neg (reached a n (d+1))))
    (allBits (lower q l) (List.finRange n))

def filterSize (n : ℕ) := 5+(n*(n*9+11)+1)+2

theorem valid_bus (db : n*n ≤ b) (hq : q+n ≤ b) (hl : l+n ≤ b) (ha : a+n ≤ b) (d : ℕ) :
    Bus b (filterSize n) (valid n q l a d) := by
  have z (i : Fin n) : Bus b (n*9+9) (lower q l i) := by
    have h := all_bus (List.finRange n) (fun j => impliesBit
      (.conj (.bit (q+j.val)) (.bit (addr j i))) (.bit (l+j.val)))
      (fun j _ => ((Bus.bit (show q+j.val < b by omega)).conj
        (Bus.bit ((addr_lt j i).trans_le db))).imp (Bus.bit (show l+j.val < b by omega)))
    rw [List.length_finRange] at h
    exact ((Bus.bit (show l+i.val < b by omega)).imp
      ((Bus.bit (show q+i.val < b by omega)).conj h)).mono (by omega)
  have r := all_bus (List.finRange n) (lower q l) (fun i _ => z i)
  rw [List.length_finRange] at r
  exact ((reached_bus ha d).conj (reached_bus ha (d+1)).neg).conj r

theorem valid_test (pm : Input m p) (hq : Holds m q (flags Q)) (hl : Holds m l (flags L))
    (ha : Holds m a (unary n L.card)) (d : ℕ) :
    (valid n q l a d).eval m = true ↔ L ∈ ideals Q d := by
  have sz : L.card ≤ n := (card_le_card (show L ⊆ (numbered p).toFinset from
    fun x _ => numbered_all p x)).trans_eq (numbered_card p)
  have cmp (i j : Fin n) :
      (Formula.bit (addr j i)).eval m = true ↔ (Point.mk j : Point p) < Point.mk i := by
    rw [Formula.eval,pm]; rfl
  have e : (Formula.neg (reached a n (d+1))).eval m = true ↔ ¬d+1 ≤ L.card := by
    rw [Formula.eval,Bool.not_eq_true',← Bool.not_eq_true,reached_ok ha sz]
  simp only [valid,Formula.eval_conj,Bool.and_eq_true,e,reached_ok ha sz,eval_all,
    List.mem_finRange,forall_const,lower,implies_eval,cmp,mem_ideals]
  change (d ≤ L.card ∧ ¬d+1 ≤ L.card) ∧
    (∀ i : Fin n, m (l+i.val) = true → m (q+i.val) = true ∧
      ∀ j : Fin n, m (q+j.val) = true ∧ (Point.mk j : Point p) < Point.mk i →
        m (l+j.val) = true) ↔ _
  simp only [flag_at hl,flag_at hq]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun x hx => (g x.index hx).1,by omega,
      fun x hx y hy lt => (g x.index hx).2 y.index ⟨hy,lt⟩⟩
  · intro h
    have := h.size
    exact ⟨⟨by omega,by omega⟩,fun _ hx => ⟨h.sub hx,fun _ g => h.down _ hx _ g.1 g.2⟩⟩

def checkIdeal (n q l b d : ℕ) :=
  Code.seq (tally l (b+1) n) ((valid n q l (b+1) d).emit (b+1+n) |>.seq
    (transfer (b+1+n) b 1))

theorem ideal_ok (pm : Input m p) (hq : Holds m q (flags Q)) (hl : Holds m l (flags L))
    (db : n*n ≤ b) (cq : q+n ≤ b) (cl : l+n ≤ b) (d : ℕ) :
    Returns m b [decide (L ∈ ideals Q d)] (n*(n+2)+(filterSize n+1))
      (max (1+n*n) (1+n+filterSize n)) (run (checkIdeal n q l b d) m) := by
  have x := cardinality hl (b := b+1) (by omega)
  let r := (run (tally l (b+1) n) m).mem
  have mat : Input r p := fun i j =>
    (x.pre _ ((addr_lt i j).trans_le (by omega))).symm.trans (pm i j)
  have g := valid_test mat (hq.agree x.pre (by rw [flags_length]; omega))
    (hl.agree x.pre (by rw [flags_length]; omega)) x.out d
  have h := valid_bus (b := b+1+n) (a := b+1) (q := q) (l := l) (n := n)
    (by omega) (by omega) (by omega) le_rfl d
  have y := ((valid n q l (b+1) d).emitted h.1 r).weaken h.2 h.2
  rw [show (valid n q l (b+1) d).eval r = decide (L ∈ ideals Q d) by
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact g),Nat.add_assoc b 1 n] at y
  unfold checkIdeal
  rw [Nat.add_assoc b 1 n]
  exact x.then_lower (y.pull (b := b) (k := 1+n) (by simp))

end PolyspacePoset.Store
