import MathProofs.DyadicRank.InverseFrame

/-! An inverse writes its last sum in the frame before copying to the
caller. Thus even an input aliasing the destination is safe. The copy
uses two of the transfers reserved for the last sum. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open Matrix SevenProduct BufferStack

namespace Line
variable {I : Type} {d : ℕ}

/-- No dependence on the original input during the final write. -/
def deliver (p : Line I d) (A : Mem → I) (out z : ℕ) (a : Mem) :=
  let u := p.run A z (z+p.words) a
  (store out (load d (z+p.offset)) u.1,u.2)

theorem Sound.deliver {p : Line I d} {f : I → Sq ℕ d × ℕ} (hp : p.Sound f)
    {plan : Plan} (ht : peak (.frame p.words p.plan) = peak plan) :
    Writes plan p.deliver f := by
  intro A out z a ha ho hs
  have hz : z+p.words+peak p.plan = z+peak plan :=
    (add_assoc _ _ _).trans (congrArg (z + ·) ht)
  let u := p.run A z (z+p.words) a
  obtain ⟨e,r⟩ := hp A z (z+p.words) a ha le_rfl (hz.trans_le hs)
  have eu : Change z (z+peak plan) a u.1 := e.widen le_rfl hz.le
  have hu : out+d^2 ≤ u.1.size := by
    rw [eu.size]
    exact ho.trans ((Nat.le_add_right _ _).trans hs)
  have hr : load d (z+p.offset) u.1 = (f (A a)).1 := congrArg Prod.fst r
  obtain ⟨ew,hw⟩ := store_spec (z := out) (load d (z+p.offset)) _ hu
    (fun _ t => (load_eq t (Or.inr (ho.trans (Nat.le_add_right _ _)))).trans hr)
  exact ⟨⟨⟨u.1,eu,ew⟩,hw⟩,congrArg Prod.snd r⟩

end Line

/-- The scalar consumes its input before the write. At a split
all four recursive calls share the same nested scratch address. -/
def invertOn (K : Driver) (B q t : ℕ) : (m : ℕ) → Pivot.Child m
  | 0 => fun A out _ a =>
    let x := A a 0 0
    let y := if x = 0 then 0 else (Bits.reciprocal B q x).1
    (store out (fun _ => of fun (_ _ : Fin 1) => y) a,
      (2*B+1)*(SevenWords.price B+6*t))
  | m+1 => (Pivot.frameLine K B q t m (invertOn K B q t m)).deliver

theorem invertOn_spec (S B q t m : ℕ) :
    Line.Writes (inversePlan m) (invertOn (driver S B q t) B q t m)
      (inverse (prepare S B q t) B q t m) := by
  induction m with
  | zero =>
    intro A out z a _ ho hs
    let x := A a 0 0
    let M := of fun (_ _ : Fin 1) => if x = 0 then 0 else (Bits.reciprocal B q x).1
    obtain ⟨e,r⟩ := store_spec (a := a) (z := out) (fun _ => M) M
      (ho.trans ((Nat.le_add_right _ _).trans hs)) (fun _ _ => rfl)
    simp only [invertOn,inverse,hold_eq]
    exact ⟨⟨⟨a,Change.refl _ _ _,e⟩,r⟩,trivial⟩
  | succ m ih =>
    rw [invertOn]
    exact (Pivot.frameLine_sound ih).deliver
      (Pivot.frame_peak (driver S B q t) B q t m (invertOn (driver S B q t) B q t m))

/-- At a non-leaf the differences and sums each read two words and
write one per position. One extra read and write return the final sum. -/
theorem combine_transfers (d : ℕ) :
    3*4*(3*d^2) + 2*d^2 ≤ 3*4*(6*d^2) := by omega

variable {I : Type} {s : ℕ}

def paddedInput (e : Fin s ≃ I) (G : Mem → Matrix I I ℕ) :
    View (2^Original.depth s s) :=
  fun a => Original.fill _ ((G a).submatrix e e)

def readInverse (e : Fin s ≃ I) (out : ℕ) (a : Mem) : Matrix I I ℕ :=
  let X := load (2^Original.depth s s) out a
  (X.submatrix (Original.jdx s s) (Original.idx s s)).submatrix e.symm e.symm

theorem readInverse_eq {a b : Mem} {l h out : ℕ} (e : Fin s ≃ I)
    (t : Change l h a b) (ho : out+(2^Original.depth s s)^2 ≤ l) :
    readInverse e out b = readInverse e out a := by
  simp only [readInverse,load_eq t (Or.inl ho)]

theorem solve_read (S B q t out z : ℕ) (e : Fin s ≃ I) (G : Mem → Matrix I I ℕ)
    (a : Mem) (hg : Line.Stable z G) (ho : out+(2^Original.depth s s)^2 ≤ z)
    (hs : z+peak (inversePlan (Original.depth s s)) ≤ a.size) :
    let m := Original.depth s s
    let u := invertOn (driver S B q t) B q t m (paddedInput e G) out z a
    Change out (z+peak (inversePlan m)) a u.1 ∧
      (readInverse e out u.1,u.2) = solve (prepare S B q t) B q t e (G a) := by
  have hx : Line.Stable z (paddedInput e G) := by
    intro b c h t
    simp only [paddedInput,hg t]
  obtain ⟨v,r⟩ := invertOn_spec S B q t (Original.depth s s) (paddedInput e G)
    out z a hx ho hs
  refine ⟨v.changes le_rfl ho le_rfl (Nat.le_add_right _ _),Prod.ext ?_ r⟩
  exact congrArg (fun X : Sq ℕ (2^Original.depth s s) =>
    (X.submatrix (Original.jdx s s) (Original.idx s s)).submatrix e.symm e.symm) v.2

end DyadicRank.Shared.Ram
