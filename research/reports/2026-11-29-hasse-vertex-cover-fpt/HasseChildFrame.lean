import HasseGridFilter
import HasseStored

/-! Active-first stack representation of the signed recursive targets.
The suspended active words share one stack across all depths. -/
namespace HasseCounting.Stack.Child
open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMActualLoop Arith Grid

def rows : (r : ℕ) → (Alphabet r → ℤ) → List ℤ
  | 0, _ => []
  | r+1, p => p (active (Alphabet r)) :: rows r (fun i => p (.inl i))

theorem rows_length (r : ℕ) (p : Alphabet r → ℤ) : (rows r p).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [rows, ih]

theorem rows_add (r : ℕ) (p q : Alphabet r → ℤ) :
    List.zipWith (· + ·) (rows r p) (rows r q) = rows r (fun i => p i + q i) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [rows, ih]

def packed (w r : ℕ) (p : Alphabet r → ℤ) := ((rows r p).map (enc w)).flatten

variable {K : Type} [DecidableEq K] {I J P B O C X T U A : K} {u : Wiring K}
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

theorem suspend (h : [I,J,P,A,T].Nodup) (w r : ℕ) (p : Alphabet (r+1) → ℤ)
    {s : Store K} (hp : s P = packed w (r+1) p) (hi : s I = unary w)
    (hj : s J = []) (ht : s T = []) :
    Runs (popWord I J P A T) s
      (s[P ↦ packed w r (fun i => p (.inl i))][A ↦ enc w (p (active (Alphabet r))) ++ s A])
      (4*w+3) := by
  simpa only [enc_length] using popWord_runs h (enc w (p (active (Alphabet r))))
    (packed w r (fun i => p (.inl i))) (s := s) hp (by rw [enc_length, hi]) hj ht

theorem resume (h : [I,J,A,P,T].Nodup) (w r : ℕ) (p : Alphabet (r+1) → ℤ)
    (rest : List Bool) {s : Store K} (hp : s P = packed w r (fun i => p (.inl i)))
    (ha : s A = enc w (p (active (Alphabet r))) ++ rest) (hi : s I = unary w)
    (hj : s J = []) (ht : s T = []) :
    Runs (popWord I J A P T) s (s[A ↦ rest][P ↦ packed w (r+1) p]) (4*w+3) := by
  simpa only [enc_length, hp, packed, rows, List.map_cons, List.flatten_cons] using
    popWord_runs h _ rest (s := s) ha (by rw [enc_length, hi]) hj ht

theorem shift (h : (I :: J :: P :: B :: O :: C :: X :: T :: U :: u.list).Nodup)
    {w : ℕ} (hw : 0 < w) (r : ℕ) (p q : Alphabet r → ℤ)
    {s : Store K} (hp : s P = packed w r p) (hb : s B = packed w r q)
    (hi : s I = unary w) (hj : s J = []) (ho : s O = []) (hc : s C = [])
    (hx : s X = []) (ht : s T = []) (hu : s U = []) (clear : u.Clear s) :
    Runs (addTable I J P B O C X T U u) s (s[P ↦ packed w r (fun i => p i + q i)])
      (r*(25*w+23)+2) := by
  simpa only [rows_add, rows_length, packed] using
    addTable_runs h hw (rows r p) (rows r q) (by simp [rows_length]) hp hb hi hj ho hc hx ht hu clear

open CoMoMSquareSystem

/-- Local frame invariant. Negative coordinates can lose at most one
slot count per level, even on branches that later return zero. -/
def Range (R M n r : ℕ) (p : Alphabet r → ℤ) : Prop :=
  ∀ i, -(((R-r)*M : ℕ) : ℤ) ≤ p i ∧ p i ≤ n

theorem range_root (R M n : ℕ) (p : Alphabet R → ℕ) (h : ∀ i, p i ≤ n) :
    Range R M n R (fun i => p i) := by
  intro i
  simp [h i]

theorem range_child {R M n r : ℕ} {p : Alphabet (r+1) → ℤ}
    (h : Range R M n (r+1) p) (hr : r+1 ≤ R) (a : OffsetLE (Alphabet r) M) :
    Range R M n r (inactiveTarget (fun i => p (.inl i)) a.val) := by
  intro i
  have hu : a.val i ≤ M :=
    (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans a.prop
  have hb := h (.inl i)
  rw [inactiveTarget_apply, show R-r = R-(r+1)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem descend (h : (I :: J :: P :: B :: O :: C :: X :: T :: U :: u.list).Nodup)
    {w r : ℕ} (hw : 0 < w) (p : Alphabet (r+1) → ℤ) (a : Alphabet r → ℕ)
    {s : Store K} (hp : s P = packed w r (fun i => p (.inl i)))
    (hb : s B = packed w r (fun i => -(a i : ℤ)))
    (hi : s I = unary w) (hj : s J = []) (ho : s O = []) (hc : s C = [])
    (hx : s X = []) (ht : s T = []) (hu : s U = []) (clear : u.Clear s) :
    Runs (addTable I J P B O C X T U u) s
      (s[P ↦ packed w r (inactiveTarget (fun i => p (.inl i)) a)]) (r*(25*w+23)+2) := by
  have eq : ⇑(inactiveTarget (fun i => p (.inl i)) a) =
      (fun i => p (.inl i) + -(a i : ℤ)) := by funext i; simp [sub_eq_add_neg]
  rw [eq]
  exact shift h hw r _ _ hp hb hi hj ho hc hx ht hu clear

theorem ascend (h : (I :: J :: P :: B :: O :: C :: X :: T :: U :: u.list).Nodup)
    {w r : ℕ} (hw : 0 < w) (p : Alphabet (r+1) → ℤ) (a : Alphabet r → ℕ)
    {s : Store K} (hp : s P = packed w r (inactiveTarget (fun i => p (.inl i)) a))
    (hb : s B = packed w r (fun i => (a i : ℤ)))
    (hi : s I = unary w) (hj : s J = []) (ho : s O = []) (hc : s C = [])
    (hx : s X = []) (ht : s T = []) (hu : s U = []) (clear : u.Clear s) :
    Runs (addTable I J P B O C X T U u) s
      (s[P ↦ packed w r (fun i => p (.inl i))]) (r*(25*w+23)+2) := by
  simpa only [inactiveTarget_apply, sub_add_cancel] using
    shift h hw r (inactiveTarget (fun i => p (.inl i)) a) (fun i => (a i : ℤ))
      hp hb hi hj ho hc hx ht hu clear

/-- Multiplicities in slot order, independent of the alphabet depth. -/
theorem bump_slots {M : ℕ} (m : Fin M → ℕ) (k : Fin M) :
    bump (List.ofFn m) k.val = List.ofFn (VertexCoverMoments.bump m k) := by
  apply List.ext_getElem
  · simp [length_bump]
  intro j hj hj'
  rw [getElem_bump]
  simp only [List.getElem_ofFn, VertexCoverMoments.bump]
  split
  · rename_i he
    subst j
    simp
  · rename_i he
    rw [Function.update_of_ne (by intro eq; exact he (congrArg Fin.val eq.symm))]
    simp

end HasseCounting.Stack.Child
