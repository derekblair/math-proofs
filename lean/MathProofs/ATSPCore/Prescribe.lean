import MathProofs.ATSPCore.RawPorts

/-! Try every sparse row setting. Pay for the link guard on every
setting. The signed assignment list runs only when the link bit is set. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def rowDepth (a L : ℕ) := a+a*(L+3)
def rowAlphabet (n a : ℕ) := n*((a+1)*n)
def rowsWeight (n a L : ℕ) := (rowAlphabet n a+1)^rowDepth a L

/-- Reserve space to copy a whole row prescription, all masks and
the choice at this depth, including a unary loop cursor. -/
def ledger (n a L : ℕ) :=
  8*((n+a+1)^2+rowAlphabet n a+rowDepth a L+1)

def trialCap (n a b : ℕ) :=
  guardCap (money n b) (Guard.guardFee n a) (Chip.matchFee n a b)

def assignCap (n a b L : ℕ) :=
  seqCap (rowAlphabet n a) (money n b) (ledger n a L) (rowDepth a L) (trialCap n a b)

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (dta : Packet V I b) (P : Parts V) (A : Finset I)
  (W : Finset (I × I)) (B : Finset (V × V))

def start (V I : Type) : Fixed V I := ⟨∅,fun _ => none,id⟩

def examine (f : Fixed V I) := fire c.test (Guard.encode P A W B f)

def trial (f : Fixed V I) :=
  filtered (examine c P A W B f) true
    (fire c.matchNet (Chip.broadcast dta.data dta.direct P A f.H f.r f.t))

def assign :=
  sequence c.small (ledger N₀ A₀ L) univ (start V I) putRow (fixBudget A W L)
    (trial c dta P A W B)

variable {P A W B}
variable (sq : P.R.card = P.U.card)
  (hw : W ∈ smallSets (I × I) (A.card-1)) (hb : B ∈ smallSets (V × V) W.card)

include sq hw hb in
lemma trial_ok (f : Fixed V I) (hf : f ∈ settings V I (fixBudget A W L)) :
    FitsRun (trial c j P A W B f)
      (if Stream.linkTest P A W B L f then
        Hungarian.solve P.R P.U (edgeCost j.N P A f.H f.r f.t) else none)
      1 (trialCap N₀ A₀ b) := by
  obtain ⟨_,g,t,p⟩ := c.guards ⟨P,A,W,B,f,hw,hb,hf⟩
  apply filtered_ok g t p le_rfl
  intro _
  simp only [FitsRun,one_mul]
  exact c.matching ⟨j.N,P,A,f.H,f.r,f.t,sq,j.bound⟩

include sq hw hb in
theorem assign_ok :
    FitsRun (assign c j P A W B) (Stream.assign j.N P A W B L)
      (rowsWeight N₀ A₀ L) (assignCap N₀ A₀ b L) := by
  have h := sequence_bound c.small (ledger N₀ A₀ L) univ (start V I) putRow
    (fixBudget A W L) _ _ le_rfl (trial_ok c j sq hw hb)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_option,mul_one] at h
  have ha := card_le_univ A
  have hW := small_size hw
  have depth : fixBudget A W L ≤ rowDepth A₀ L :=
    Nat.add_le_add ha (Nat.mul_le_mul_right _ (by omega))
  exact h.lift (Nat.pow_le_pow_right (by omega) depth) (seqCap.mono depth le_rfl)

end ATSPCore.Meter
