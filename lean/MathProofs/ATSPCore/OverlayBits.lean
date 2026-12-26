import MathProofs.ATSPCore.Adapter
import MathProofs.ATSPCore.EncodedSearch

/-! Recover the mandatory exceptional relation by a Boolean circuit
on the original matrix and factor ports. Row and column flags are
restricted to the retained mask when preparing the optimization job. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

abbrev Detector (V I : Type) (b : ℕ) := Net (Address V I b ⊕ V) (V × V)

def lowFee (n a b : ℕ) := n*n*testCost a b+n*n

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def Detects (c : Detector V I b) :=
  ∀ (a : Instance V I b) (S : Finset V),
    let r := fire c (load (a,S))
    (∀ u v, r.value (u,v) = true ↔ a.N.low a.w u v) ∧
      r.ticks ≤ lowFee N₀ A₀ b ∧ r.peak ≤ lowFee N₀ A₀ b

/-- One low test for each ordered pair, in the orders of `Enum`. -/
def detectProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] (b : ℕ) :
    Makes (given (load (V := V) (I := I) (b := b)))
      (Fintype.card (V × V)*testCost (Fintype.card I) b)
      (Bank.of fun p : V × V => fun z => z.1.N.low z.1.w p.1 p.2) :=
  make _ fun p => loaded.low p.1 p.2

def detectNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] (b : ℕ) : Detector V I b :=
  (detectProgram V I b).net

theorem generated_detector [Emit.Enum V] [Emit.Enum I] [DecidableEq V] :
    (detectNet V I b).ops.length ≤ lowFee N₀ A₀ b ∧ Detects (detectNet V I b) := by
  have h : (detectNet V I b).ops.length ≤ Fintype.card (V × V)*testCost A₀ b :=
    (detectProgram V I b).size
  rw [Fintype.card_prod] at h
  have le := Nat.add_le_add_right h (N₀*N₀)
  refine ⟨(Nat.le_add_right ..).trans le,fun a S => ?_⟩
  dsimp only
  rw [fire_exact,Fintype.card_prod]
  exact ⟨fun u v => (detectProgram V I b).compiled (a,S) (u,v),le,le⟩

theorem detector (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    ∃ c : Detector V I b, c.ops.length ≤ lowFee (Fintype.card V) (Fintype.card I) b ∧ Detects c :=
  let _ : Emit.Enum V := ⟨Emit.Order.all V⟩
  let _ : Emit.Enum I := ⟨Emit.Order.all I⟩
  ⟨_,generated_detector⟩

open Emit

lemma revector (s : Mask V) : vector (subsetOf s) = s := by
  funext i
  simp [vector,subsetOf]

def withOverlay (c : Kit V I b L) (d : Detector V I b)
    (x : Address V I b → Bool) (s : Mask V) :=
  (fire d (Sum.elim x s)).seq (N₀*N₀) fun e =>
    dispatchBits c (subsetOf s) (feed x s e (fun p => x (.inl p)))

theorem overlay_ok (c : Kit V I b (cap V L)) {d : Detector V I b} (hd : Detects d)
    (a : Instance V I b) (s : Mask V) :
    let S := subsetOf s
    let m := (univ \ S).card
    let g := dispatchCap N₀ A₀ b (cap V L) m
    let p := lowFee N₀ A₀ b + prep N₀ A₀ b
    Models (withOverlay c d (fields a) s) (dispatch a.N a.w S L (a.N.low a.w) a.w)
      (p + scale N₀ S.card m A₀ (cap V L)*g) (p+g) := by
  have first := hd a (subsetOf s)
  simp only [load,revector] at first
  obtain ⟨e,t,u⟩ := first
  have eq : (fire d (Sum.elim (fields a) s)).value = asEdge (a.N.low a.w) := by
    funext ⟨x,y⟩
    exact Bool.eq_iff_iff.mpr ((e x y).trans decide_eq_true_iff.symm)
  have h := dispatch_bits c a (subsetOf s) (a.N.low a.w) a.w a.price
  simp only [source,revector] at h
  have le : N₀*N₀ ≤ lowFee N₀ A₀ b := Nat.le_add_left ..
  simp only [withOverlay,Run.seq,eq,add_assoc]
  exact ⟨h.value,h.safe,Nat.add_le_add t h.work,
    max_le (u.trans (Nat.le_add_right ..)) (Nat.add_le_add le h.liveBits)⟩

end ATSPCore.Meter
