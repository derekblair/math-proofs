import MathProofs.DyadicRank.GridMoments
import MathProofs.DyadicRank.SlotSelection
import MathProofs.DyadicRank.ArchivedPaths

/-! Store and reopen the signed boards in selection order. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier
variable {n : ℕ} {h : Heap n} {p d : ℕ} {N : Input n} {xs ys vs : List (Fin n)}
variable {o : Order (Fin n)} {v : Image n}

structure Panel (xs : List (Fin n)) where
  z : Selected xs.toFinset
  divisor : Word (spanBits n (keys z.ids).card + 1)
  coeffs : Words (spanBits n (keys z.ids).card + 1)

def save (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs :=
  let z := panelSelection h p xs
  let u := slotBoard h p xs z
  ⟨z,u.divisor,u.coeffs⟩

def reopen (K : Type) [Field K] (h : Heap n) (p : ℕ) (xs : List (Fin n)) (u : Panel xs) :=
  render K xs.toFinset (keys u.z.ids) (readBoard xs u.z u.coeffs)
    (readInt u.divisor) (indicator h p xs)

theorem reopen_eq (K : Type) [Field K] (t : Index h p (panel N xs ys).1) :
    reopen K h p xs (save h p xs) = asStrip K N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,hm⟩ := slotBoard_spec t
  dsimp only [reopen,save]
  erw [hm,hd,hs,indicator_eq t]
  rfl

theorem det_eq (t : Index h p (panel N xs ys).1) :
    readInt (save h p xs).divisor = denominator N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,_⟩ := slotBoard_spec t
  dsimp only [save]
  erw [hd,hs]
  rfl

def Tree : ℕ → List (Fin n) → Type
  | 0, _ => Unit
  | d+1, vs => Tree d (left vs) × Tree d (right vs) × Panel (left vs) × Panel (right vs)

def record (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs
  | 0, _, _ => ()
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    (record h d (left vs) a.1,record h d (right vs) a.2,
      save h b.1 (left vs),save h b.2 (right vs))

def factors (K : Type) [Field K] (v : Image n) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs → Store (Fin n) K d
  | 0, _, _, _ => lookup K v
  | d+1, vs, p, f =>
    let a := v.mem.read (p-1)
    let b := v.mem.read p
    ⟨factors K v d (left vs) a.1 f.1,factors K v d (right vs) a.2 f.2.1,
      reopen K v.mem b.1 (left vs) f.2.2.1,reopen K v.mem b.2 (right vs) f.2.2.2⟩

def divisors : (d : ℕ) → (vs : List (Fin n)) → Tree d vs → ℕ
  | 0, _, _ => 1
  | d+1, vs, f =>
    (divisors d (left vs) f.1 * divisors d (right vs) f.2.1) *
    ((readInt f.2.2.1.divisor).natAbs * (readInt f.2.2.2.divisor).natAbs)

theorem divisors_eq (t : Represents h d p (route N d vs).1) :
    divisors d vs (record h d vs p) = common N d vs := by
  induction d generalizing vs p with
  | zero => rfl
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [record,divisors,common,ih t.2.1,ih t.2.2.1,det_eq t.2.2.2.1,det_eq t.2.2.2.2]

theorem factors_eq (K : Type) [Field K] (e : Ready o N v)
    (t : Represents v.mem d p (route N d vs).1) :
    factors K v d vs p (record v.mem d vs p) = buildOver K N d vs := by
  induction d generalizing vs p with
  | zero =>
    rw [factors,buildOver]
    funext x y
    simp only [lookup,edge,e.mem]
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [record,factors,buildOver,ih t.2.1,ih t.2.2.1,
      reopen_eq K t.2.2.2.1,reopen_eq K t.2.2.2.2]
    rfl

end DyadicRank.Cache.Slots
