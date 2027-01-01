import MathProofs.DyadicRank.OverlayPorts

/-! A fixed-width stack writer. The width register moves down by b
at each push. Only the observer sees the accumulated charges. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ}

/-- Separate counts of bit selectors, adder columns, bits crossing
the payload port, branch tests and complemented data bits. -/
structure Meter where
  mux : ℕ
  columns : ℕ
  bits : ℕ
  tests : ℕ
  flips : ℕ

def Meter.plus (c r : Meter) : Meter :=
  ⟨c.mux+r.mux,c.columns+r.columns,c.bits+r.bits,c.tests+r.tests,c.flips+r.flips⟩

abbrev PortState (W : Type) (k : ℕ) := Word (cursorWidth k) × Payload W k

/-- Fixed-distance wiring inserts the new cell. The subtrahend b
is a parameter, so its complement is constant. -/
def writePort (b k : ℕ) (qs : List ℕ) : PortState Unit k × Meter :=
  qs.foldl (fun (v : PortState Unit k × Meter) q =>
    let d := Barrel.subtractWord (cursorWidth k) v.1.1.val b
    let p := narrow (2*k) (q + 2^(2*b)*v.1.2.1.val)
    ((d.1,p,()),v.2.plus ⟨0,d.2,2*(2*k),1,0⟩))
    ((narrow (cursorWidth k) k,narrow (2*k) 0,()),⟨0,0,0,0,0⟩)

theorem writePort_take {qs : List ℕ} (hc : Cells b qs) (i : ℕ) (hi : i ≤ qs.length)
    (hk : b*i ≤ k) :
    writePort b k (qs.take i) =
      ((boundary b k i,narrow (2*k) (stack b qs i),()),⟨0,i*cursorWidth k,i*(2*(2*k)),i,0⟩) := by
  induction i with
  | zero => simp [writePort,boundary,room,stack]
  | succ i ih =>
    have hle := (Nat.mul_le_mul_left b (Nat.le_succ i)).trans hk
    have hu := (stack_lt hc i (Nat.le_of_lt hi)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hle))
    have hd : (boundary b k i).val = room b k (i+1)+b := by rw [boundary_val,grow hk]
    have hsub : Barrel.subtractWord (cursorWidth k) (boundary b k i).val b =
        (boundary b k (i+1),cursorWidth k) := by
      have hs : (boundary b k i).val-b = room b k (i+1) := by omega
      exact (Barrel.subtractWord_spec (y := b) (boundary b k i).isLt (by omega)).trans
        (congrArg (fun x => (narrow (cursorWidth k) x,cursorWidth k)) hs)
    have hp := ih (Nat.le_of_lt hi) hle
    unfold writePort at hp ⊢
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,hp,stack_succ b hi]
    simp only [List.foldl_cons,List.foldl_nil,hsub,narrow_ok _ _ hu,Meter.plus,
      Nat.succ_mul,Nat.zero_add]

/-- The end tag transfers control to the two joins. -/
def beginPort (b k : ℕ) (w : W) (qs : List ℕ) : PortState W k × Meter :=
  let r := writePort b k qs
  let z := packPort k r.1.1 0 1 r.1.2.1.val
  ((r.1.1,z.1,w),r.2.plus ⟨z.2.1,z.2.2,2*(2*k),1,0⟩)

def entryCost (k t : ℕ) : Meter :=
  ⟨2*(2*k*cursorWidth k),t*cursorWidth k+2*(2*k),(t+1)*(2*(2*k)),t+1,0⟩

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

/-- State at a reference cut. Only the boundary, word and workspace
are arguments to the subsequent controller. -/
def portAt (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (i : ℕ) : PortState W k :=
  (boundary b k i,imageAt b k B t f w qs h i)

theorem beginPort_eq (e : Layout b k B t f w qs h) (hk : 0 < k) :
    beginPort b k w qs = (portAt b k B t f w qs h t,entryCost k t) := by
  have hw := writePort_take e.cells t e.length.symm.le e.space
  rw [List.take_of_length_le e.length.le] at hw
  have hu := (stack_lt e.cells t e.length.symm.le).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 e.space))
  have hp := (image_ports e t le_rfl).2
  have hs := liveAt_start b k B f w qs h e.length
  have ho : 1 < 2^k := (show 1 ≤ k from hk).trans_lt Nat.lt_two_pow_self
  simp only [hs,startLive,narrow_ok k 1 ho,narrow_ok k 0 (by positivity)] at hp
  have he : (imageAt b k B t f w qs h t).2 = w := congrArg Live.work hs
  simp only [beginPort,hw,narrow_ok _ _ hu,hp,portAt,entryCost,Meter.plus,
    Nat.zero_add,Nat.add_mul,Nat.one_mul]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl he.symm)) rfl

end DyadicRank.Radix.PrimeTape.Overlay
