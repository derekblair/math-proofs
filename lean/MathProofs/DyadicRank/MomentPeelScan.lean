import MathProofs.DyadicRank.MomentPeelBit
import MathProofs.DyadicRank.MomentPeelMaximum

/-! Each stage consumes the previous decoded column. In particular
the colour sent to the gate is obtained from actual sampled bits.
The price here counts only the three physical exchanges. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentWire (Cells)
open MomentReuse (Keeps)
open MomentTwin (discover)
open Route (Input)
variable {n : ℕ}

def scan (N : Input n) (s : Cells) : Pass (Fin n → Bool) :=
  let a := transfer (fun x => MomentTicket.field ((discover N).1.left x)) s
  let b := switches (flags N a.1) a.2.1
  let c := switches (select N b.1) b.2.1
  (c.1,c.2.1,a.2.2+b.2.2+c.2.2)

def traffic (n : ℕ) := 6*space n + 6*n + 6*n

theorem within {s t : Cells} (h : Keeps n s t) : Keeps (space n) s t :=
  ⟨h.size,fun j hj => h.tail j ((flags_fit n).trans hj)⟩

theorem scan_spec (N : Input n) {s : Cells} (hs : space n ≤ s.length) :
    let y := scan N s
    y.1 = colour N ∧ Keeps (space n) s y.2.1 ∧ y.2.2 = traffic n := by
  let a := transfer (labels N) s
  let b := switches (flags N a.1) a.2.1
  let c := switches (select N b.1) b.2.1
  obtain ⟨ha,ka,ta⟩ := transfer_spec (labels N) (s := s) hs
  have hx : n ≤ a.2.1.length := ((flags_fit n).trans hs).trans_eq ka.size.symm
  obtain ⟨hb,kb,tb⟩ := switches_spec (flags N a.1) hx
  have hy : n ≤ b.2.1.length := hx.trans_eq kb.size.symm
  obtain ⟨hc,kc,tc⟩ := switches_spec (select N b.1) hy
  have h : c.1 = colour N := hc.trans ((congrArg (select N) hb).trans
    (congrArg (fun v => select N (flags N v)) ha))
  exact ⟨h,ka.step ((within kb).step (within kc)),congrArg₂ Nat.add (congrArg₂ Nat.add ta tb) tc⟩

end DyadicRank.MomentPeel
