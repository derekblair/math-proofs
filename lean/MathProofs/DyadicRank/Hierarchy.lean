import MathProofs.DyadicRank.Layout

/-! Stored dyadic factors over any commutative ring. A vector is read
only on its source shore. Sharing one inner product across the target
shore is accounted for separately in ProductCost. -/
noncomputable section
namespace DyadicRank.Hier
open Finset
variable {V K : Type} [CommRing K]

abbrev Kernel (V K : Type) := V → V → K
abbrev Strip (V K : Type) := List ((V → K) × (V → K))

def entry (a : Strip V K) (x y : V) := (a.map fun p => p.1 x * p.2 y).sum

def act (s : Finset V) (a : Strip V K) (z : V → K) (x : V) :=
  (a.map fun p => p.1 x * ∑ y ∈ s, p.2 y * z y).sum

def rev (a : Strip V K) : Strip V K := a.map Prod.swap

def send (P : (V → K) → V → K) (a : Strip V K) : Strip V K :=
  a.map fun p => (P p.1, p.2)

def combine (A B : Kernel V K) (s : Finset V) (x y : V) :=
  ∑ i ∈ s, A x i * B i y

theorem entry_add (a b : Strip V K) (x y : V) :
    entry (a ++ b) x y = entry a x y + entry b x y := by simp [entry]

theorem entry_rev (a : Strip V K) (x y : V) : entry (rev a) x y = entry a y x := by
  simp [entry, rev, Function.comp_def, mul_comm]

theorem act_eq (s : Finset V) (a : Strip V K) (z : V → K) (x : V) :
    act s a z x = ∑ y ∈ s, entry a x y * z y := by
  induction a with
  | nil => simp [act, entry]
  | cons p a ih =>
    simp only [act, entry, List.map_cons, List.sum_cons, add_mul, sum_add_distrib,
      mul_sum, mul_assoc] at *
    rw [ih]

theorem send_eq (s : Finset V) (P : (V → K) → V → K) (a : Strip V K)
    (A : Kernel V K) (x y : V) (hp : ∀ z, P z x = ∑ i ∈ s, A x i * z i) :
    entry (send P a) x y = combine A (entry a) s x y := by
  induction a with
  | nil => simp [entry, send, combine]
  | cons p a ih =>
    simp only [send, entry, combine, List.map_cons, List.sum_cons, hp, mul_add,
      sum_add_distrib, sum_mul, mul_assoc] at *
    rw [ih]

structure Node (V K X : Type) where
  ll : X
  rr : X
  lr : Strip V K
  rl : Strip V K

def Store (V K : Type) : ℕ → Type
  | 0 => Kernel V K
  | d+1 => Node V K (Store V K d)

def Fits (r : ℕ) : (d : ℕ) → Store V K d → Prop
  | 0, _ => True
  | d+1, a => a.lr.length ≤ r ∧ a.rl.length ≤ r ∧ Fits r d a.ll ∧ Fits r d a.rr

def flip : (d : ℕ) → Store V K d → Store V K d
  | 0, a => fun i j => a j i
  | d+1, a => ⟨flip d a.ll, flip d a.rr, rev a.rl, rev a.lr⟩

variable [DecidableEq V]

def Holds (A : Kernel V K) : (d : ℕ) → List V → Store V K d → Prop
  | 0, vs, a => ∀ x ∈ vs.toFinset, ∀ y ∈ vs.toFinset, a x y = A x y
  | d+1, vs, a =>
    Holds A d (left vs) a.ll ∧ Holds A d (right vs) a.rr ∧
    (∀ x ∈ (left vs).toFinset, ∀ y ∈ (right vs).toFinset, entry a.lr x y = A x y) ∧
    (∀ x ∈ (right vs).toFinset, ∀ y ∈ (left vs).toFinset, entry a.rl x y = A x y)

def mv : (d : ℕ) → List V → Store V K d → (V → K) → V → K
  | 0, vs, a, z, x => ∑ y ∈ vs.toFinset, a x y * z y
  | d+1, vs, a, z, x =>
    if x ∈ (left vs).toFinset then
      mv d (left vs) a.ll z x + act (right vs).toFinset a.lr z x
    else mv d (right vs) a.rr z x + act (left vs).toFinset a.rl z x

def accumulate (p : Strip V K) (x y : V) (z : K) :=
  p.foldr (fun t v => t.1 x * t.2 y + v) z

omit [DecidableEq V] in
theorem accumulate_eq (p : Strip V K) (x y : V) (z : K) :
    accumulate p x y z = z + entry p x y := by
  induction p with
  | nil => simp [accumulate, entry]
  | cons t p ih =>
    change t.1 x * t.2 y + accumulate p x y z = _
    rw [ih]
    simp only [entry, List.map_cons, List.sum_cons]
    ring

def update : (d : ℕ) → Store V K d → Strip V K → Store V K d
  | 0, a, p => fun i j => accumulate p i j (a i j)
  | d+1, a, p => ⟨update d a.ll p, update d a.rr p, a.lr ++ p, a.rl ++ p⟩

theorem flip_ok (A : Kernel V K) (d : ℕ) (vs : List V) (a : Store V K d)
    (h : Holds A d vs a) : Holds (fun x y => A y x) d vs (flip d a) := by
  induction d generalizing vs with
  | zero => exact fun i hi j hj => h j hj i hi
  | succ d ih =>
    obtain ⟨hl,hr,hx,hy⟩ := h
    refine ⟨ih _ _ hl, ih _ _ hr, ?_, ?_⟩
    · exact fun i hi j hj => (entry_rev _ _ _).trans (hy j hj i hi)
    · exact fun i hi j hj => (entry_rev _ _ _).trans (hx j hj i hi)

theorem partition (vs : List V) :
    vs.toFinset = (left vs).toFinset ∪ (right vs).toFinset := by
  rw [← List.toFinset_append, join]

theorem mv_ok (A : Kernel V K) (d : ℕ) (vs : List V) (a : Store V K d)
    (hn : vs.Nodup) (h : Holds A d vs a) (z : V → K) (x : V) (hx : x ∈ vs.toFinset) :
    mv d vs a z x = ∑ i ∈ vs.toFinset, A x i * z i := by
  induction d generalizing vs with
  | zero =>
    rw [mv]
    exact sum_congr rfl fun i hi => by rw [h x hx i hi]
  | succ d ih =>
    obtain ⟨hl,hr,h₁,h₂⟩ := h
    obtain ⟨nl,nr,hj⟩ := shores hn
    rw [partition, mem_union] at hx
    rw [mv, partition vs, sum_union hj]
    split
    next e =>
      rw [ih _ _ nl hl e, act_eq]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [h₁ x e i hi])
    next e =>
      have ex := hx.resolve_left e
      rw [ih _ _ nr hr ex, act_eq, add_comm]
      exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [h₂ x ex i hi])

theorem update_ok (A : Kernel V K) (d : ℕ) (vs : List V) (a : Store V K d)
    (h : Holds A d vs a) (p : Strip V K) :
    Holds (fun i j => A i j + entry p i j) d vs (update d a p) := by
  induction d generalizing vs with
  | zero =>
    intro i hi j hj
    simp only [update, accumulate_eq, h i hi j hj]
  | succ d ih =>
    obtain ⟨hl,hr,hx,hy⟩ := h
    refine ⟨ih _ _ hl, ih _ _ hr, ?_, ?_⟩
    · intro i hi j hj
      simp only [update, entry_add, hx i hi j hj]
    · intro i hi j hj
      simp only [update, entry_add, hy i hi j hj]

end DyadicRank.Hier
