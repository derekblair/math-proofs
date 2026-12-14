import MathProofs.SchreierDipole.Balance

/-! An exact encoding for short sums of translates. All comparisons have
a no-carry check. The base is a speed choice and has no mathematical role. -/
namespace SchreierDipole.Affine

def base : ℕ := 1048576

theorem pos : 0 < base := by decide

def encode (l : List ℕ) : ℕ := (l.map (base ^ ·)).sum

private theorem split_digit (l : List ℕ) (i : ℕ) :
    ∃ u v : ℕ, encode l = u + base^i * (l.count i + base*v) ∧
      u * base ≤ l.length * base^i := by
  induction l with
  | nil => exact ⟨0, 0, by simp [encode]⟩
  | cons a l ih =>
    obtain ⟨u,v,e,h⟩ := ih
    rw [show encode (a :: l) = base^a + encode l by simp [encode],
      e, List.count_cons, List.length_cons, Nat.succ_mul]
    by_cases he : a = i
    · subst a
      refine ⟨u, v, ?_, by omega⟩
      simp only [beq_self_eq_true, ite_true, Nat.mul_add, Nat.mul_one]
      omega
    simp only [beq_iff_eq, he, ite_false, Nat.add_zero]
    by_cases lt : a < i
    · refine ⟨base^a + u, v, by omega, ?_⟩
      rw [Nat.add_mul, ← Nat.pow_succ]
      have := Nat.pow_le_pow_right pos lt
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ a by omega)
      refine ⟨u, base^j + v, ?_, by omega⟩
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
      simp only [Nat.mul_add]
      omega

theorem digit {l : List ℕ} (h : l.length < base) (i : ℕ) :
    encode l / base^i % base = l.count i := by
  obtain ⟨u,v,e,b⟩ := split_digit l i
  have p := Nat.pow_pos pos (n := i)
  have small : u < base^i := by
    apply Nat.lt_of_mul_lt_mul_right
    exact lt_of_le_of_lt b (by rw [Nat.mul_comm (base^i)]; exact Nat.mul_lt_mul_of_pos_right h p)
  rw [e, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_le_of_lt List.count_le_length h)]

structure Pack where
  p : ℕ
  n : ℕ
  size : ℕ

namespace Pack
def zero : Pack := ⟨0,0,0⟩
def atom (i : ℕ) : Pack := ⟨base^i,0,1⟩
def plus (r s : Pack) : Pack := ⟨r.p+s.p,r.n+s.n,r.size+s.size⟩
def minus (r : Pack) : Pack := ⟨r.n,r.p,r.size⟩
def times (m : ℕ) (r : Pack) : Pack := ⟨m*r.p,m*r.n,m*r.size⟩
def shift (j : ℕ) (r : Pack) : Pack := ⟨base^j*r.p,base^j*r.n,r.size⟩
def agrees (r s : Pack) : Bool :=
  (r.p + s.n == s.p + r.n) && decide (r.size + s.size < base)

variable {F : Type*} [AddCommGroup F] {f : ℕ → F} {x y : F} {r s : Pack}

def Valid (f : ℕ → F) (r : Pack) (x : F) : Prop :=
  ∃ l k, encode l = r.p ∧ encode k = r.n ∧ l.length + k.length = r.size ∧
    (l.map f).sum - (k.map f).sum = x

theorem valid_zero : Valid f zero 0 := ⟨[], [], by simp [encode, zero]⟩
theorem valid_atom (i : ℕ) : Valid f (atom i) (f i) := ⟨[i], [], by simp [encode, atom]⟩

theorem Valid.plus (a : Valid f r x) (b : Valid f s y) : Valid f (r.plus s) (x+y) := by
  obtain ⟨l,k,p,n,h,rfl⟩ := a
  obtain ⟨u,v,q,m,g,rfl⟩ := b
  refine ⟨l++u,k++v, ?_⟩
  simp only [encode, List.map_append, List.sum_append, List.length_append, plus] at *
  exact ⟨by rw [p,q], by rw [n,m], by omega, by abel⟩

theorem Valid.minus (a : Valid f r x) : Valid f r.minus (-x) := by
  obtain ⟨l,k,p,n,h,rfl⟩ := a
  exact ⟨k,l,n,p,by simpa [Pack.minus, Nat.add_comm] using h, by abel⟩

theorem Valid.times (a : Valid f r x) (m : ℕ) : Valid f (times m r) (m • x) := by
  induction m with
  | zero => simpa [Pack.times, zero] using (valid_zero (f := f))
  | succ m ih => simpa [Pack.times, Pack.plus, Nat.succ_mul, succ_nsmul] using ih.plus a

private theorem translated (j : ℕ) (l : List ℕ) :
    encode (l.map (j + ·)) = base^j * encode l := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    simp only [encode, List.map_cons, List.sum_cons, Nat.mul_add, Nat.pow_add] at *
    rw [ih]

theorem Valid.shift (a : Valid f r x) (j : ℕ) (T : F ≃+ F)
    (h : ∀ i, f (j+i) = T (f i)) : Valid f (shift j r) (T x) := by
  obtain ⟨l,k,p,n,b,rfl⟩ := a
  refine ⟨l.map (j+·),k.map (j+·),by rw [translated,p];rfl, by rw [translated,n];rfl,
    by simpa [Pack.shift] using b, ?_⟩
  simp [List.map_map, Function.comp_def, h, map_list_sum]

theorem Valid.eq (a : Valid f r x) (b : Valid f s y) (h : r.agrees s) : x = y := by
  obtain ⟨l,k,p,n,b₁,rfl⟩ := a
  obtain ⟨u,v,q,m,b₂,rfl⟩ := b
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have same : encode (l++v) = encode (u++k) := by
    simp only [encode, List.map_append, List.sum_append] at *
    rw [p,m,q,n,h.1]
  have perm : (l++v).Perm (u++k) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [← digit (l := l++v) (by simp only [List.length_append]; omega),
        ← digit (l := u++k) (by simp only [List.length_append]; omega), same]
  have eq := (perm.map f).sum_eq
  simp only [List.map_append, List.sum_append] at eq
  exact sub_eq_sub_iff_add_eq_add.mpr eq

end Pack
end SchreierDipole.Affine
