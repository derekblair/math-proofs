import MathProofs.HasseJump.ExtremaBounds
import MathProofs.HasseJump.CountBatch

/-! # Signed products for extrema tables

Only the local transition contributes a sign or zero. Child coefficients
enter through names, so a zero child coefficient never changes the code.
-/
namespace HasseJump.Extrema.Program
open CountProgram CountProgram.Builder Finset SignedBags URMTreewidth
open Sheets (Same integral polarity charge)
open scoped Classical
noncomputable section

def IsSign (d : ℤ) : Prop := d = 0 ∨ |d| = 1

theorem IsSign.scale {d e : ℤ} (h : IsSign d) (u : |e| = 1) : IsSign (e*d) := by
  rcases h with rfl|h
  · exact Or.inl (mul_zero _)
  · exact Or.inr (by rw [abs_mul,u,h,one_mul])

def signedPair (a b : Names) (d : ℤ) : Line :=
  if d = 0 then [] else term a b d

variable {p : Plan} {a b : Names} {x y : ℤ} {V K : Type}

theorem signedPair_spec (l : Signed p a x) (r : Signed p b y) {d : ℤ} (h : IsSign d) :
    Denotes p (signedPair a b d) (x * (y * d)) := by
  unfold signedPair
  by_cases e : d = 0
  · rw [ite_eq_left e,e,mul_zero,mul_zero]
    exact Builder.zero _
  · rw [ite_eq_right e,← mul_assoc,mul_comm (x*y)]
    exact term_spec l r (Or.resolve_left h e)

def orderLine [DecidableEq V] (A : Finset V) (a b : Names) (f : (V → ℕ) → ℤ) : Line :=
  (univ : Finset (WeakOrder A)).toList.flatMap fun w =>
    signedPair a b (charge w * f (rank w))

theorem orderLine_spec [DecidableEq V] (l : Signed p a x) (r : Signed p b y)
    (A : Finset V) (f : (V → ℕ) → ℤ) (h : ∀ z, IsSign (f z)) :
    Denotes p (orderLine A a b f) (x * (y * integral A f)) := by
  let g := fun w : WeakOrder A => charge w * f (rank w)
  have localSign (w : WeakOrder A) : IsSign (g w) :=
    (h _).scale (by simp only [charge,polarity,abs_pow,abs_neg,abs_one,one_pow])
  have sum := collect (p := p) (univ : Finset (WeakOrder A)).toList
    (fun w => signedPair a b (g w)) g (x*y)
    (fun w _ => by rw [mul_assoc]; exact signedPair_spec l r (localSign w))
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset,mul_assoc] at sum
  exact sum

def UnitTest (k : Test K) := ∀ s n, IsSign (k s n)

theorem test_unit (u : Key K) : UnitTest (test u) := by
  intro s n
  unfold test
  split
  · exact Or.inr abs_one
  · exact Or.inl rfl

theorem constant (h : Keeps [] p) : Signed p (1,0) 1 := by
  have unit : Signed [] (1,0) 1 := ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩⟩
  exact unit.keep h

def unaryLine (xs : List (Key K)) (i : Key K → Names) (k : Test K) : Line :=
  xs.flatMap fun u => signedPair (i u) (1,0) (k u.1 u.2)

def rowsOf (xs : List (Key K)) (v : Key K → ℤ) : Rows K := xs.map fun u => (u,v u)

theorem unaryLine_spec (base : Keeps [] p) (xs : List (Key K)) (i : Key K → Names)
    (v : Key K → ℤ) (h : ∀ u ∈ xs, Signed p (i u) (v u)) {k : Test K} (ok : UnitTest k) :
    Denotes p (unaryLine xs i k) (read (rowsOf xs v) k) := by
  have sum := collect (p := p) xs (fun u => signedPair (i u) (1,0) (k u.1 u.2))
    (fun u => v u * k u.1 u.2) 1 (fun u hu => by
      rw [one_mul]
      simpa only [one_mul] using signedPair_spec (h u hu) (constant base) (ok u.1 u.2))
  rw [one_mul] at sum
  simp only [read,rowsOf,List.map_map,Function.comp_def]
  exact sum

variable [DecidableEq K]

theorem connect_unit (X : Finset (Pin K)) (i j : K) {k : Test K} (h : UnitTest k) :
    UnitTest (connect X i j k) := by
  intro s n
  unfold connect
  split
  · split
    · exact h _ _
    · split
      · rcases h (close i j s) (n+1) with e|e
        · exact Or.inl (by rw [e,neg_zero])
        · exact Or.inr (by rw [abs_neg,e])
      · exact Or.inl rfl
  · exact h _ _

/-- The two child level signs are constant for the pair. The joint
order supplies the third sign through `orderLine`. -/
def jointTest (X Y : Finset (Pin K)) (k : Test K) (u v : Key K) (z : Pin K → ℕ) : ℤ :=
  if Same X u.1.1 z ∧ Same Y v.1.1 z then
    polarity (X.image u.1.1).card * polarity (Y.image v.1.1).card *
      k (fuse X Y u.1 v.1 z) (u.2+v.2)
  else 0

theorem joint_sign (X Y : Finset (Pin K)) {k : Test K} (h : UnitTest k)
    (u v : Key K) (z : Pin K → ℕ) : IsSign (jointTest X Y k u v z) := by
  unfold jointTest
  split
  · apply IsSign.scale (h _ _)
    simp only [abs_mul,polarity,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  · exact Or.inl rfl

def jointLine (X Y : Finset (Pin K)) (xs ys : List (Key K)) (i j : Key K → Names)
    (k : Test K) : Line :=
  xs.flatMap fun u => ys.flatMap fun v =>
    orderLine (X ∪ Y) (i u) (j v) (jointTest X Y k u v)

theorem jointLine_spec (X Y : Finset (Pin K)) (xs ys : List (Key K)) (i j : Key K → Names)
    (l r : Key K → ℤ) (hl : ∀ u ∈ xs, Signed p (i u) (l u))
    (hr : ∀ v ∈ ys, Signed p (j v) (r v)) {k : Test K} (ok : UnitTest k) :
    Denotes p (jointLine X Y xs ys i j k)
      (fork X Y (read (rowsOf xs l)) (read (rowsOf ys r)) k) := by
  let f := fun u v => orderLine (X ∪ Y) (i u) (j v) (jointTest X Y k u v)
  let g := fun u v => r v * integral (X ∪ Y) (jointTest X Y k u v)
  have inner (u) (hu : u ∈ xs) :
      Denotes p (ys.flatMap (f u)) (l u * (ys.map (g u)).sum) :=
    collect ys (f u) (g u) (l u) fun v hv =>
      orderLine_spec (hl u hu) (hr v hv) _ _ (joint_sign X Y ok u v)
  have outer := collect (p := p) xs (fun u => ys.flatMap (f u))
    (fun u => l u * (ys.map (g u)).sum) 1 (fun u hu => by rw [one_mul]; exact inner u hu)
  rw [one_mul] at outer
  simp only [fork,read,rowsOf,List.map_map,Function.comp_def]
  exact outer

end
end HasseJump.Extrema.Program
