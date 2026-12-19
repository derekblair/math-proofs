import MathProofs.ATSPCore.Typed
import MathProofs.ATSPCore.RecognizeBits
import MathProofs.ATSPCore.PolyArithmetic

/-! The obstruction oracle of a fixed type map, generated from the gate
constructions. Cleanness of a retained set is tested on bits: no four retained
labels violate a rectangle and no three retained labels violate a triangle.
Each test compares two signed sums of price digits. Any cleanliness test that
rebuilds on an extended bank drives the greedy deletion witness, so the oracle
is the generated program of that witness for the rectangle and triangle test. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X : Type} {G : Bank X} {b : ℕ}

lemma fits_sub_pairs {a c d e : ℤ} (ha : fits a b) (hc : fits c b) (hd : fits d b)
    (he : fits e b) : fits (a + c - (d + e)) (b+2) ∧ fits (a + c - (d + e) - 1) (b+2) := by
  unfold fits at *
  rw [pow_add]
  norm_num
  omega

lemma fits_sub_triples {a c d e f g : ℤ} (ha : fits a b) (hc : fits c b) (hd : fits d b)
    (he : fits e b) (hf : fits f b) (hg : fits g b) :
    fits (a + c + d - (e + f + g)) (b+3) ∧ fits (a + c + d - (e + f + g) - 1) (b+3) := by
  unfold fits at *
  rw [pow_add]
  norm_num
  omega

/-- One more, as a word: a literal per requested bit. -/
@[macro_inline] def WordBits.addOne (h : WordBits G k n a) : WordBits G (addCost n k 1) n
    (fun x => a x + 1) := h.add fun i _ => Has.lit _ (digit 1 i)

/-- A table entry read on any bank that locates its digits. -/
def TableBits.weaken (h : TableBits G b f) (i : Into G D) : TableBits D b f :=
  ⟨h.bound,fun k hk => i (h.read k hk)⟩

/-- The gate budget of the sum of two, or three, table entries as a word of `n` bits. -/
def sum2 (n : ℕ) := addCost n 0 0
def sum3 (n : ℕ) := addCost n (sum2 n) 0

/-- The gate budget of one equality test of two words of costs `k` and `l`,
each of `w+1` bits. -/
def wordEqCost (w k l : ℕ) : ℕ :=
  (addCost (w+1) (addCost (w+1) k 1) (l+1)) + (addCost (w+1) k (l+1)) + 2

/-- Two words are equal exactly when the first is not below the second and the
second is not below the first. The lower test reads the difference less one, so
both differences must fit `w` bits. -/
def WordBits.equal (w : ℕ) {A B : X → ℤ} (hA : WordBits G k (w+1) A) (hB : WordBits G l (w+1) B)
    (hf : ∀ x, fits (A x - B x) w ∧ fits (A x - B x - 1) w) :
    Has G (wordEqCost w k l) (fun x => A x = B x) := by
  have lt : Has G (addCost (w+1) (addCost (w+1) k 1) (l+1)) (fun x => A x < B x) :=
    ((((hA.addOne).add hB.inv).convert (fun x => by ring)).negative (fun x => (hf x).1)).convert
      (fun x => by omega)
  have le : Has G (addCost (w+1) k (l+1)) (fun x => A x - B x - 1 < 0) :=
    ((hA.add hB.inv).convert (fun x => by ring)).negative (fun x => (hf x).2)
  refine (((lt.neg).bin le And).convert fun x => ?_).mono (by unfold wordEqCost; omega)
  constructor
  · rintro ⟨h1,h2⟩
    linarith
  · intro e
    exact ⟨by linarith,by linarith⟩

/-- The gate budgets of the rectangle and the triangle test at width `b`. -/
def pairEqCost (b : ℕ) := wordEqCost (b+2) (sum2 (b+3)) (sum2 (b+3))
def tripleEqCost (b : ℕ) := wordEqCost (b+3) (sum3 (b+4)) (sum3 (b+4))

variable {V : Type}

/-- The rectangle identity on the price digits: the two crossed sums of four
prices agree, each read as a word of `b+3` bits. -/
def rectEq (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v))
    (q : V × V × V × V) :
    Has G (pairEqCost b) (fun x => w x q.1 q.2.2.1 + w x q.2.1 q.2.2.2 =
      w x q.1 q.2.2.2 + w x q.2.1 q.2.2.1) :=
  let f (m : ℕ) (a : V × V) : WordBits G 0 m (fun x => w x a.1 a.2) :=
    read_signed (n := m) (j a.1 a.2).bound (j a.1 a.2).read
  (f (b+3) (q.1,q.2.2.1)).add (f (b+3) (q.2.1,q.2.2.2)) |>.equal (b+2)
    ((f (b+3) (q.1,q.2.2.2)).add (f (b+3) (q.2.1,q.2.2.1))) (fun x =>
    fits_sub_pairs ((j q.1 q.2.2.1).bound x) ((j q.2.1 q.2.2.2).bound x)
      ((j q.1 q.2.2.2).bound x) ((j q.2.1 q.2.2.1).bound x))

/-- The triangle identity on the price digits: the two directed sums of three
prices agree, each read as a word of `b+4` bits. -/
def triEq (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v))
    (q : V × V × V) :
    Has G (tripleEqCost b) (fun x => w x q.1 q.2.1 + w x q.2.1 q.2.2 + w x q.2.2 q.1 =
      w x q.1 q.2.2 + w x q.2.2 q.2.1 + w x q.2.1 q.1) :=
  let f (m : ℕ) (a : V × V) : WordBits G 0 m (fun x => w x a.1 a.2) :=
    read_signed (n := m) (j a.1 a.2).bound (j a.1 a.2).read
  ((f (b+4) (q.1,q.2.1)).add (f (b+4) (q.2.1,q.2.2))).add (f (b+4) (q.2.2,q.1)) |>.equal (b+3)
    (((f (b+4) (q.1,q.2.2)).add (f (b+4) (q.2.2,q.2.1))).add (f (b+4) (q.2.1,q.1)))
    (fun x => fits_sub_triples ((j q.1 q.2.1).bound x) ((j q.2.1 q.2.2).bound x)
      ((j q.2.2 q.1).bound x) ((j q.1 q.2.2).bound x) ((j q.2.2 q.2.1).bound x)
      ((j q.2.1 q.1).bound x))

variable {T : Type}

/-- No violated rectangle on four labels: a label condition fails, or the two
crossed sums of prices agree. -/
def noRect [DecidableEq T] [DecidableEq V] (r : V → T) (w : X → V → V → ℤ) (u u' v v' : V) :
    Wire X :=
  fun x => r u ≠ r u' ∨ u = u' ∨ u = v ∨ u = v' ∨ u' = v ∨ u' = v' ∨ v = v' ∨
    w x u v + w x u' v' = w x u v' + w x u' v

/-- No violated triangle on three labels: a label condition fails, or the two
directed sums of prices agree. -/
def noTri [DecidableEq T] [DecidableEq V] (r : V → T) (w : X → V → V → ℤ) (x y z : V) :
    Wire X :=
  fun a => r x ≠ r y ∨ r x ≠ r z ∨ x = y ∨ x = z ∨ y = z ∨
    w a x y + w a y z + w a z x = w a x z + w a z y + w a y x

lemma noRect_iff [DecidableEq T] [DecidableEq V] (r : V → T) (w : X → V → V → ℤ) (u u' v v' : V)
    (x : X) : noRect r w u u' v v' x ↔ ¬ Typed.Rect r (w x) u u' v v' := by
  simp only [noRect,Typed.Rect]
  tauto

lemma noTri_iff [DecidableEq T] [DecidableEq V] (r : V → T) (w : X → V → V → ℤ) (x y z : V)
    (a : X) : noTri r w x y z a ↔ ¬ Typed.Tri r (w a) x y z := by
  simp only [noTri,Typed.Tri]
  tauto

/-- The gate budget of "every member satisfies a wire of cost `k`". -/
def allCost (n k : ℕ) := n*(k+3)+2

/-- Every member of a mask satisfies the wire. -/
def allMembers [Fintype V] [Enum V] {M : V → Wire X} (h : Into (Bank.of M) G)
    (p : V → Wire X) (hp : ∀ v, Has G k (p v)) :
    Has G (allCost (Fintype.card V) k) (fun x => ∀ v ∈ members M x, p v x) :=
  ((every _ fun v => (member h v).bin (hp v) (fun p q => p → q)).convert fun _ => by
    simp only [mem_members]).mono (by unfold allCost; simp only [zero_add]; nlinarith)

/-- The gate budget of the rectangle and triangle tests of a fixed type map. -/
def typedCost (n b : ℕ) :=
  allCost n (allCost n (allCost n (allCost n (pairEqCost b + 2)))) +
    allCost n (allCost n (allCost n (tripleEqCost b + 2))) + 1

/-- Cleanness of the retained set for the type map `r`, on the price digits. -/
def typedClean [Fintype V] [Enum V] [DecidableEq V] [DecidableEq T] (r : V → T)
    (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v))
    {M : V → Wire X} (h : Into (Bank.of M) G) :
    Has G (typedCost (Fintype.card V) b) (fun x => Typed.Clear r (w x) (members M x)) := by
  let rectangle (q : V × V × V × V) :
      Has G (pairEqCost b + 2) (fun x => noRect r w q.1 q.2.1 q.2.2.1 q.2.2.2 x) := by
    have cost : 1 + pairEqCost b + 1 ≤ pairEqCost b + 2 := by omega
    have pair : Has G (1 + pairEqCost b + 1)
        (fun x => noRect r w q.1 q.2.1 q.2.2.1 q.2.2.2 x) :=
      ((Has.lit G (r q.1 ≠ r q.2.1 ∨ q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2 ∨
        q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2 ∨ q.2.2.1 = q.2.2.2)).bin (rectEq w j q) Or).convert
        (fun x => by simp only [noRect,or_assoc])
    exact pair.mono cost
  let triangle (q : V × V × V) :
      Has G (tripleEqCost b + 2) (fun x => noTri r w q.1 q.2.1 q.2.2 x) := by
    have cost : 1 + tripleEqCost b + 1 ≤ tripleEqCost b + 2 := by omega
    have triple : Has G (1 + tripleEqCost b + 1) (fun x => noTri r w q.1 q.2.1 q.2.2 x) :=
      ((Has.lit G (r q.1 ≠ r q.2.1 ∨ r q.1 ≠ r q.2.2 ∨ q.1 = q.2.1 ∨ q.1 = q.2.2 ∨
        q.2.1 = q.2.2)).bin (triEq w j q) Or).convert (fun x => by simp only [noTri,or_assoc])
    exact triple.mono cost
  have first : Has G (allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (allCost (Fintype.card V) (pairEqCost b + 2)))))
      (fun a => ∀ u ∈ members M a, ∀ u' ∈ members M a, ∀ v ∈ members M a, ∀ v' ∈ members M a,
        noRect r w u u' v v' a) :=
    allMembers h _ fun u => allMembers h _ fun u' => allMembers h _ fun v =>
      allMembers h _ fun v' => rectangle (u,u',v,v')
  have second : Has G (allCost (Fintype.card V) (allCost (Fintype.card V)
        (allCost (Fintype.card V) (tripleEqCost b + 2))))
      (fun a => ∀ x ∈ members M a, ∀ y ∈ members M a, ∀ z ∈ members M a, noTri r w x y z a) :=
    allMembers h _ fun x => allMembers h _ fun y => allMembers h _ fun z => triangle (x,y,z)
  have cost : allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
      (allCost (Fintype.card V) (pairEqCost b + 2)))) +
      allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (tripleEqCost b + 2))) + 1 ≤ typedCost (Fintype.card V) b := by
    unfold typedCost
    omega
  have both : Has G (allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (allCost (Fintype.card V) (pairEqCost b + 2)))) +
        allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
          (tripleEqCost b + 2))) + 1)
      (fun a => Typed.Clear r (w a) (members M a)) :=
    (first.bin second And).convert fun a => by simp only [Typed.Clear,← noRect_iff,← noTri_iff]
  exact both.mono cost

/-- The typed cleanliness test rebuilds on any extended bank and any mask bank. -/
def typedCleanTest [Fintype V] [Enum V] [DecidableEq V] [DecidableEq T] (r : V → T)
    (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v)) :
    CleanTest G (typedCost (Fintype.card V) b) (fun x => Typed.Clear r (w x)) :=
  fun i h => typedClean r w (fun u v => (j u v).weaken i) h

variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]

/-- The obstruction oracle for the type map `r`: the greedy typed witness in
the order of `Enum`, generated from the gate constructions for the rectangle
and triangle test. -/
def typedProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :=
  oracle_gates (typedCleanTest r (fun z : Instance V I b × Finset V => z.1.w)
    (loaded (V := V) (I := I) (b := b)).price) mask_loaded

/-- The typed engine reads only the price digits of an instance. -/
def typedNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) : Engine V I b := (typedProgram V I r b).net

theorem typed_size (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
    (typedNet V I r b).ops.length ≤ gOracleCost (Fintype.card V) (typedCost (Fintype.card V) b) :=
  (typedProgram V I r b).size

variable [DecidableEq V] {T : Type}

/-- The greedy typed witness for the deletion order `l`. -/
noncomputable def typedIn [DecidableEq T] (r : V → T) (l : List V) (a : Instance V I b)
    (S : Finset V) := witnessOf (Typed.Clear r a.w) l S

/-- The typed engine returns the greedy typed witness for the deletion order of `Enum`. -/
theorem typed_run [DecidableEq T] (r : V → T) (a : Instance V I b) (S : Finset V) :
    (typedNet V I r b).run (load (a,S)) = vector (typedIn r (Emit.Enum.items V) a S) :=
  funext fun v => Bool.eq_iff_iff.mpr (((typedProgram V I r b).compiled (a,S) v).trans (by
    dsimp only
    rw [members_of]
    exact (vector_iff _ _).symm))

/-- The typed engine serves its greedy witness: it reports it for every
retained set. -/
theorem typed_serves [DecidableEq T] (r : V → T) (a : Instance V I b) :
    Serves (typedNet V I r b) (fields a) (typedIn r (Emit.Enum.items V) a) := typed_run r a

end ATSPCore.Circuit

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n b : X → ℕ}

/-- The typed gate count is a polynomial expression of the label count and
the price width. -/
lemma typed (h : Poly s n) (g : Poly s b) : Poly s (fun x => typedCost (n x) (b x)) := by
  simp only [typedCost,allCost,pairEqCost,tripleEqCost,wordEqCost,sum2,sum3,addCost]
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

/-- One exponent bounds the typed gate count for every label count and width
below `N`. -/
theorem typed_poly :
    ∃ e : ℕ, ∀ n b N : ℕ, n ≤ N → b ≤ N → typedCost n b ≤ (N+2)^e := by
  have h : Poly (fun x : ℕ × ℕ => max x.1 x.2) Prod.fst := Poly.input (fun x => le_max_left ..)
  have g : Poly (fun x : ℕ × ℕ => max x.1 x.2) Prod.snd := Poly.input (fun x => le_max_right ..)
  obtain ⟨e,le⟩ := typed h g
  refine ⟨e,fun n b N hn hb => ?_⟩
  exact (le (n,b)).trans (Nat.pow_le_pow_left (by simpa using max_le hn hb) e)

end ATSPCore.Meter.Poly
