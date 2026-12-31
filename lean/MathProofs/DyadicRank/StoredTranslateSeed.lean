import MathProofs.DyadicRank.StoredTranslateLoad

/-! The register bank is fully initialized twice. Use the inverse
numbering to load inputs, and the answer test to reset adjoints. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (Word narrow)
open Batch (bits lt_two_pow)
open StoredNumber (Reg Addr back hot)
open StoredArena (lengths)
open StoredReserve (Program Files localRun)
open MomentPacked.Cursor (fill set_eq)
variable {ws : List ℕ} {m w D n p L : ℕ}

def seed (s : Block ws m w) (v : Fin m → Word w) : ℕ → Program ws Unit
  | 0 => .done ()
  | j+1 =>
    if h : j < m then chain (seed s v j) fun _ => s.put ⟨j,h⟩ (v ⟨j,h⟩)
    else seed s v j

theorem seed_run (s : Block ws m w) (v : Fin m → Word w) (A : ℕ)
    (hd : 0+m*w < 2^D) (f : Files ws) (j : ℕ) (hj : j ≤ m) :
    localRun A (seed s v j) f =
      ((),Function.update f s.slot (fill D 0 v (f s.slot) j).1,j*s.rate A) := by
  induction j with
  | zero =>
    have he : Function.update f s.slot (f s.slot) = f := by
      funext i
      by_cases h : i = s.slot
      · subst i; rw [Function.update_self]
      · rw [Function.update_of_ne h]
    simp only [seed,localRun,fill,he,Nat.zero_mul]
  | succ j ih =>
    have h : j < m := hj
    simp only [seed,dite_eq_left h,chain_run,ih (Nat.le_of_lt h),Block.put_run,fill,
      MomentPacked.Cursor.bind,set_eq _ _ _ hd,Function.update_self,
      Function.update_idem,Nat.succ_mul]

def file (n e p b r L B : ℕ) : Fin (lengths n e p b r L B).length :=
  ⟨5,by change 5 < 8; decide⟩

def registers (e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    Block (lengths n e p b r L B) (Fintype.card (Reg n p P.k)) b :=
  ⟨file n e p b r L B,(StoredFile.fits b P hl hk).1⟩

theorem init_run (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (x : Reg n p P.k → ℕ) (f : Files (lengths n e p b r L B)) :
    let N := Fintype.card (Reg n p P.k)
    let s := registers e b r B P hl hk
    let v := fun j : Addr n p P.k => narrow b (x (back j).1)
    let y := StoredNumber.init (bits (StoredFile.capacity n p b L)) b x (f s.slot)
    localRun A (seed s v N) f = ((),Function.update f s.slot y.1,N*s.rate A) := by
  intro N s v y
  exact seed_run s v A ((StoredFile.fits b P hl hk).1.trans_lt (lt_two_pow _)) f N le_rfl

theorem reset_run (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (f : Files (lengths n e p b r L B)) :
    let N := Fintype.card (Reg n p P.k)
    let s := registers e b r B P hl hk
    let v := fun j : Addr n p P.k => narrow b (hot j).1
    let y := StoredNumber.reset n p P.k (bits (StoredFile.capacity n p b L)) b (f s.slot)
    localRun A (seed s v N) f = ((),Function.update f s.slot y.1,N*s.rate A) := by
  intro N s v y
  exact seed_run s v A ((StoredFile.fits b P hl hk).1.trans_lt (lt_two_pow _)) f N le_rfl

end DyadicRank.StoredTranslate
