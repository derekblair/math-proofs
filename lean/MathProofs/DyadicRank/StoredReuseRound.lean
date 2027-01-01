import MathProofs.DyadicRank.StoredReuseCalls

/-! A round starts with an arbitrary bank and a supplied program.
The installer and all invocations share that bank. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream

structure Round (q : ℕ) where
  ports : Code (ZMod q)
  body : Code (ZMod q)
  out : ℕ
  sites : List ℕ
  inputs : List (Code (ZMod q))

variable {q w : ℕ} (d : Round q) (b : Bank)

def endPos := cursor (d.body ++ d.ports)

def fitsRound (m : ℕ) :=
  legal (d.body ++ d.ports) ∧ spaced d.ports d.body ∧
  d.sites.length ≤ endPos d ∧ d.inputs.length ≤ m ∧
  ∀ a ∈ d.inputs, Input d.body d.ports d.out d.sites a

def run (w : ℕ) :=
  calls q w d.body.length (entry d.ports d.body 0) d.out d.sites d.inputs
    (install w b d.ports d.body 0)

def charge (w : ℕ) :=
  4*d.body.length + ((run d b w).moves + d.inputs.length * (6*(records d.body).length))

theorem run_spec [NeZero q] {m : ℕ} (hq : q < 2^w) (h : fitsRound d m)
    (hc : endPos d < 2^w) (hb : endPos d*w ≤ b.size) :
    (run d b w).answers = d.inputs.map (reply d.body d.out d.sites) ∧
    Ready w (run d b w).bank d.ports d.body 0 ∧ (run d b w).bank.size = b.size ∧
    charge d b w ≤ (1 + 6*m)*endPos d := by
  obtain ⟨hl,hs,hn,hm,hi⟩ := h
  obtain ⟨ha,hd,_⟩ := install_spec hq hl hs hc hb (Nat.two_pow_pos w)
  obtain ⟨hz,hr,hx,ht⟩ := calls_spec hq hs hc (hb.trans_eq ha.symm) hd d.inputs hi
  refine ⟨hx,hr,hz.trans ha,?_⟩
  have hj : cursor d.ports + 6*d.body.length ≤ endPos d := descriptor_count hs
  have hk : 5*cursor (d.body ++ d.ports) + d.sites.length ≤ 6*endPos d := by
    change 5*endPos d + d.sites.length ≤ _
    omega
  exact (Nat.add_le_add (show 4*d.body.length ≤ endPos d by omega)
    (ht.trans (Nat.mul_le_mul hm hk))).trans_eq (by ring)

end DyadicRank.StoredReuse.Machine
