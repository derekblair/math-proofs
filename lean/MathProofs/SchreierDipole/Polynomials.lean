import MathProofs.SchreierDipole.Digits
import Mathlib.Algebra.Group.End

/-! Integer relations among translates of eight possible offsets.
The full test permits translating a hypothesis before adding multiples.
The second test evaluates the same relations in the coinvariants. -/

namespace SchreierDipole.Affine

structure Row where
  p : List ℕ
  n : List ℕ
  deriving Inhabited

variable {F : Type*} [AddCommGroup F]

structure Values (F : Type*) [AddCommGroup F] where
  T : AddAut F
  f : ℕ → F
  step : ∀ i, f (8+i) = T (f i)

namespace Values

theorem shifted (v : Values F) (j i : ℕ) :
    v.f (8*j+i) = (j • v.T) (v.f i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm (8*j), Nat.add_assoc, v.step, ih, succ_nsmul']
    rfl

theorem fold (v : Values F) (i : ℕ) :
    v.f i = ((i/8) • v.T) (v.f (i%8)) := by
  rw [← shifted, Nat.add_comm, Nat.mod_add_div]

end Values

namespace Row
def zero : Row := ⟨[], []⟩
def val (r : Row) (f : ℕ → F) : F := (r.p.map f).sum - (r.n.map f).sum
def pack (r : Row) : Pack := ⟨encode r.p, encode r.n, r.p.length + r.n.length⟩
def flat (r : Row) : Pack := ⟨encode (r.p.map (·%8)), encode (r.n.map (·%8)),
  r.p.length + r.n.length⟩

theorem valid (r : Row) (f : ℕ → F) : Pack.Valid f r.pack (r.val f) :=
  ⟨r.p,r.n,rfl,rfl,rfl,rfl⟩

variable {Q : Type*} [AddCommGroup Q]

theorem validFlat (r : Row) (v : Values F) (π : F →+ Q) (inv : ∀ a, π (v.T a) = π a) :
    Pack.Valid (fun i => π (v.f i)) r.flat (π (r.val v.f)) := by
  have it (j : ℕ) (x : F) : π ((j • v.T) x) = π x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul']
      exact (inv _).trans ih
  have he (i : ℕ) : π (v.f (i%8)) = π (v.f i) := by
    exact (it _ _).symm.trans (congrArg π (v.fold i).symm)
  refine ⟨_,_,rfl,rfl,by simp [flat],?_⟩
  simp [List.map_map, Function.comp_def, he, val, map_list_sum]

end Row

structure Term where
  index : ℕ
  exp : ℕ
  coeff : ℕ
  neg : Bool

abbrev Proof := List Term

def combine (rows : List Row) (pack : Row → Pack) (stride : ℕ) : Proof → Pack
  | [] => .zero
  | t :: l =>
    let r := (rows[t.index]?.getD Row.zero)
    let b := Pack.times t.coeff (Pack.shift (stride*t.exp) (pack r))
    (if t.neg then b.minus else b).plus (combine rows pack stride l)

def Holds (rows : List Row) (f : ℕ → F) := ∀ r ∈ rows, r.val f = 0

theorem combine_valid {pack : Row → Pack} {stride : ℕ} {rows : List Row} {f : ℕ → F}
    (ok : ∀ r ∈ rows, Pack.Valid f (pack r) 0)
    (empty : Pack.Valid f (pack Row.zero) 0)
    (shift : ∀ e : ℕ, ∃ T : F ≃+ F, ∀ i, f (stride*e+i) = T (f i))
    (p : Proof) : Pack.Valid f (combine rows pack stride p) 0 := by
  induction p with
  | nil => exact Pack.valid_zero
  | cons t p ih =>
    have ha : Pack.Valid f (pack (rows[t.index]?.getD Row.zero)) 0 := by
      cases he : rows[t.index]? with
      | none => exact empty
      | some a => exact ok a (List.mem_of_getElem? he)
    obtain ⟨T,hT⟩ := shift t.exp
    have hb := ((ha.shift _ T hT).times t.coeff)
    simp only [map_zero, nsmul_zero] at hb
    simp only [combine]
    split
    · simpa using hb.minus.plus ih
    · simpa using hb.plus ih

def follows (rows : List Row) (r : Row) (j : ℕ) (p : Proof) : Bool :=
  (r.pack.shift (8*j)).agrees (combine rows Row.pack 8 p)

theorem follows_sound (v : Values F) {rows : List Row} (h : Holds rows v.f)
    {r : Row} {j : ℕ} {p : Proof} (hp : follows rows r j p) : r.val v.f = 0 := by
  have hc := combine_valid (pack := Row.pack) (stride := 8) (rows := rows) (f := v.f)
    (fun t ht => h t ht ▸ t.valid v.f) Pack.valid_zero
    (fun e => ⟨e • v.T, v.shifted e⟩) p
  apply (j • v.T).injective
  rw [map_zero]
  exact ((r.valid _).shift _ _ (v.shifted j)).eq hc hp

def projects (rows : List Row) (target : Pack) (p : Proof) : Bool :=
  target.agrees (combine rows Row.flat 0 p)

theorem projects_sound {Q : Type*} [AddCommGroup Q] (v : Values F)
    (π : F →+ Q) (inv : ∀ a, π (v.T a) = π a)
    {rows : List Row} (h : Holds rows v.f)
    {target : Pack} {p : Proof} {x : Q}
    (hv : Pack.Valid (fun i => π (v.f i)) target x) (hp : projects rows target p) : x = 0 := by
  apply hv.eq _ hp
  apply combine_valid
  · intro r hr
    simpa only [h r hr, map_zero] using r.validFlat v π inv
  · exact Pack.valid_zero
  · exact fun e => ⟨AddEquiv.refl Q, fun i => by simp⟩

end SchreierDipole.Affine
