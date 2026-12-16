import MathProofs.ATSPCore.DispatchBill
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

theorem detector (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    ∃ c : Detector V I b, c.ops.length ≤ lowFee (Fintype.card V) (Fintype.card I) b ∧ Detects c := by
  let x := load (V := V) (I := I) (b := b)
  let y := fun z : Instance V I b × Finset V => fun i : V × V => z.1.N.low z.1.w i.1 i.2
  have data := loaded (V := V) (I := I) (b := b)
  have h := make (G := given x) (fun i : V × V => fun z => y z i)
    (fun i => data.low i.1 i.2)
  obtain ⟨c,t,e⟩ := compile x y h
  have le := Nat.add_le_add_right t (Fintype.card (V × V))
  rw [Fintype.card_prod] at le
  refine ⟨c,(Nat.le_add_right ..).trans le,fun a S => ?_⟩
  dsimp only
  rw [fire_exact,Fintype.card_prod]
  exact ⟨fun u v => e (a,S) (u,v),le,le⟩

omit [Fintype V] [Fintype I] in
lemma magnitude {z : ℤ} (h : fits z b) : |z| ≤ 2^b :=
  abs_le.mpr ⟨h.1,h.2.le⟩

omit [Fintype V] [Fintype I] in
lemma overlay_rate (a : Instance V I b) (S : Finset V) (E : V → V → Prop) :
    Bounded (a.N.overlay a.w S E a.w) (2^b) := by
  refine ⟨by positivity,fun u v => ⟨?_,fun i => ⟨magnitude (a.row u i),magnitude (a.col i v)⟩⟩⟩
  simpa [Network.overlay] using magnitude (a.price u v)

def withOverlay (c : Kit V I b (cap V L)) (d : Detector V I b)
    (a : Instance V I b) (S : Finset V) :=
  (fire d (load (a,S))).seq (N₀*N₀) fun e =>
    chooseRun c S a.w (fun x y => magnitude (a.price x y))
      ⟨_,overlay_rate a S (fun x y => e (x,y))⟩

theorem overlay_ok (c : Kit V I b (cap V L)) {d : Detector V I b} (hd : Detects d)
    (a : Instance V I b) (S : Finset V) :
    let m := (univ \ S).card
    let g := dispatchCap N₀ A₀ b (cap V L) m
    let p := lowFee N₀ A₀ b
    Models (withOverlay c d a S) (dispatch a.N a.w S L (a.N.low a.w) a.w)
      (p + scale N₀ S.card m A₀ (cap V L)*g) (p+g) := by
  obtain ⟨e,t,u⟩ := hd a S
  have eq : (fun x y => (fire d (load (a,S))).value (x,y) = true) = a.N.low a.w :=
    funext fun x => funext fun y => propext (e x y)
  have h : Models _ _ _ _ := dispatch_ok c S a.w (fun x y => magnitude (a.price x y))
    a.N _ a.w (overlay_rate a S (fun x y => (fire d (load (a,S))).value (x,y)))
  rw [eq] at h
  have le : N₀*N₀ ≤ lowFee N₀ A₀ b := Nat.le_add_left ..
  unfold withOverlay Run.seq
  simp only [eq]
  exact ⟨h.value,h.safe,Nat.add_le_add t h.work,
    max_le (u.trans (Nat.le_add_right ..)) (Nat.add_le_add le h.liveBits)⟩

end ATSPCore.Meter
