import MathProofs.DyadicRank.StoredFinishDigit

/-! The consumer interleaves each adjoint query with one replacement
of the corresponding wide CRT word. The query must remain correct
under arbitrary changes to the CRT span alone. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word)
open StoredReserve (Files Program localRun)
open StoredTranslate (Block chain chain_run Runs)
open Radix.Joint (Seed seed residue)
open MomentPacked (view)
variable {ws : List ℕ} {s k b B A U C q : ℕ} {f : Files ws} {qs : List ℕ}

structure Source (ws : List ℕ) (s : ℕ) where
  launch : Program ws Unit
  pin : Fin s → Program ws ℕ

def Good (a : Block ws s k) (A U C q : ℕ) (y : Source ws s) (z : Fin s → ℤ) : Prop :=
  ∀ f, Sized f → ∃ g,
    Runs A f y.launch () g U ∧ g a.slot = f a.slot ∧
    ∀ h, Apart a.slot g h → ∀ i, localRun A (y.pin i) h = (residue (z i) q,h,C)

def digit (b k m q : ℕ) (c : Seed) (y : Source ws s) (i : Fin s) (x : Word k) :=
  chain (y.pin i) fun v => .done (update b k m q c x v)

def turn (a : Block ws s k) (b B m q : ℕ) (y : Source ws s) :=
  let c := seed b k B m q
  chain y.launch fun _ => sweep a a (digit b k m q c y) s

def Holds (a : Block ws s k) (b B : ℕ) (z : Fin s → ℤ) (qs : List ℕ) (f : Files ws) :=
  ∀ i, view 0 s k (f a.slot) i = word b k B (z i) qs

def rate (a : Block ws s k) (A U C : ℕ) := U+s*(a.rate A+C+a.rate A)

theorem turn_run (a : Block ws s k) (y : Source ws s) (z : Fin s → ℤ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ p ∈ qs, Nat.Prime p)
    (hb : ∀ p ∈ qs, p ≤ 2^b) (hB : B < 2^k) (hk : qs.prod < 2^k)
    (hy : Good a A U C q y z) (hf : Sized f) (hx : Holds a b B z qs f) :
    ∃ h, Holds a b B z (q::qs) h ∧
      Runs A f (turn a b B qs.prod q y) () h (rate a A U C) := by
  obtain ⟨g,hg,he,hpin⟩ := hy f hf
  let op := digit b k qs.prod q (seed b k B qs.prod q) y
  let old := fun i => word b k B (z i) qs
  let new := fun i => word b k B (z i) (q::qs)
  have hop : ∀ d, Apart a.slot g d → ∀ i,
      localRun A (op i (old i)) d = (new i,d,C) := by
    intro d hd i
    simp only [op,old,new,digit,chain_run,hpin d hd i,localRun,Nat.add_zero,
      update_eq (z i) q co hp hb hB hk]
  obtain ⟨h,hv,hr⟩ := map_run a a rfl le_rfl (sized hf hg) old new
    (fun i => by rw [he]; exact hx i) op hop
  exact ⟨h,hv,Runs.thenDo hg hr⟩

end DyadicRank.StoredFinish
