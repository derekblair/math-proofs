import MathProofs.ATSPCore.BranchInput

/-! Tests on one candidate physical edge, including the locked option and target. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

variable {I : Type}

def ok (j : Branch V I b) (u v : V) (o : Option I) :=
  Eligible j.N j.P j.A j.locked j.opt j.tgt u v o

lemma enabled (u v : V) (o : Option I) :
    Has (wires V I b) 8 (fun j => ok j u v o) := by
  have a : Has (wires V I b) 0 (fun j => u ∈ j.locked) :=
    Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inl u))))),by ext; simp [pins,broadcast]⟩
  have c : Has (wires V I b) 0 (fun j => o = j.opt u) :=
    Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (u,o))))))),by ext; simp [pins,broadcast]⟩
  have t : Has (wires V I b) 0 (fun j => v = j.tgt u) :=
    Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (u,v))))))),by ext; simp [pins,broadcast]⟩
  have lock := a.bin (c.bin t And) (fun p q => p → q)
  have e := rates (V := V) (I := I) (b := b)
  cases o with
  | none =>
    have direct : Has (wires V I b) 0 (fun j => j.N.direct u v) :=
      Has.input ⟨.inr (.inl (u,v)),by ext; simp only [pins,broadcast,Branch.instanceOf]; exact decide_eq_true_iff⟩
    have g := direct.bin ((Has.input (rowPort v)).bin lock And) And
    exact (g.mono (by decide : _ ≤ 8)).convert (by simp [ok,Eligible,Network.allowed])
  | some i =>
    have act : Has (wires V I b) 0 (fun j => i ∈ j.A) :=
      Has.input ⟨.inr (.inr (.inr (.inr (.inl i)))),by ext; simp [pins,broadcast]⟩
    have g := (Has.input (e.emit u i)).bin (Has.input (e.accept i v)) And
    exact ((g.bin (act.bin lock And) And).mono (by decide : _ ≤ 8)).convert
      (by simp [ok,Eligible,Network.allowed])

def offerFee (b : ℕ) := addCost (b+4) 0 0

lemma priceBits (u v : V) (o : Option I) : WordBits (wires V I b) (offerFee b) (b+4)
    (fun j => j.N.charge u v o) := by
  have e := rates (V := V) (I := I) (b := b)
  cases o with
  | none =>
    have h := e.price u v
    exact fun i hi => (read_signed (n := b+4) h.bound h.read i hi).mono (Nat.zero_le _)
  | some i =>
    have l := e.row u i
    have r := e.col i v
    exact (read_signed l.bound l.read).add (read_signed r.bound r.read)

def lowerFee (b : ℕ) := subCost (b+4) (offerFee b) (offerFee b)

lemma cheaper (u v : V) (o p : Option I) :
    Has (wires V I b) (lowerFee b) (fun j => j.N.charge u v o < j.N.charge u v p) := by
  have a := priceBits (b := b) u v o
  have h := (subtract a (priceBits u v p)).negative (w := b+3) (by
    intro j
    have := abs_le.mp (charge_bound j.rate u v o)
    have := abs_le.mp (charge_bound j.rate u v p)
    have : 0 < (2:ℤ)^b := by positivity
    rw [fits,show (2:ℤ)^(b+3) = 8*2^b by ring]
    omega)
  exact h.convert (fun _ => sub_neg)

end ATSPCore.Chip
