import MathProofs.DyadicRank.OverlayWriter

/-! Route one reverse step using only a width, the payload and the
workspace. The control test reads the carry of d + complement(k) + 1.
The position field of the arithmetic primitive has width zero. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B i t L : ℕ}

def portTest (s : PortState W k) := before s.1 (narrow (cursorWidth k) k)

def portPrime (b : ℕ) (s : PortState W k) :=
  (unpackPort s.1 s.2.1).1.2.2 % 2^(2*b)

def pairStep (b k B : ℕ) (ask : Query W) (q : Entry) (x m : ℕ) (w : W) :=
  let j := narrow 0 0
  let s : Live W 0 k := ⟨j,narrow k m,narrow k x,w⟩
  let v := updateLive b B ask q j s
  (v.value.val,v.modulus.val,v.work)

theorem pairStep_eq (b B : ℕ) (ask : Query W) (q : Entry) (s : Live W L k) (j : Word L) :
    pairStep b k B ask q s.value.val s.modulus.val s.work =
      let v := updateLive b B ask q j s
      (v.value.val,v.modulus.val,v.work) := by
  have hm : narrow k s.modulus.val = s.modulus := Fin.ext (narrow_ok _ _ s.modulus.isLt)
  have hx : narrow k s.value.val = s.value := Fin.ext (narrow_ok _ _ s.value.isLt)
  simp only [pairStep,hm,hx,updateLive]

/-- The stack splits at a fixed offset. The query uses the cell
read by the two cuts. The evidence of primality has no data bits. -/
private def portBody (b B : ℕ) (ask : Query W) (s : PortState W k) (q : Entry)
    (r : (ℕ × ℕ × ℕ) × ℕ × ℕ) : PortState W k × Meter :=
  let d := advance (cursorWidth k) s.1.val b
  let v := pairStep b k B ask q r.1.1 r.1.2.1 s.2.2
  let z := packPort k d.1 v.1 v.2.1 (r.1.2.2 / 2^(2*b))
  ((d.1,z.1,v.2.2),⟨r.2.1+z.2.1,r.2.2+z.2.2+d.2,2*(2*k),0,2*(2*k)⟩)

def portStep (b B : ℕ) (ask : Query W) (s : PortState W k)
    (hp : (portPrime b s).Prime) : PortState W k × Meter :=
  let r := unpackPort s.1 s.2.1
  portBody b B ask s ⟨r.1.2.2 % 2^(2*b),hp⟩ r

def stepCost (k : ℕ) : Meter :=
  ⟨6*(2*k*cursorWidth k),4*(2*k)+cursorWidth k,2*(2*k),0,2*(2*k)⟩

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem portTest_eq (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    portTest (portAt b k B t f w qs h i) = (decide (0 < i),cursorWidth k) := by
  have hw : k < 2^cursorWidth k := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
  simp only [portTest,portAt,before_spec,boundary_val,narrow_ok _ _ hw]
  refine Prod.ext ?_ rfl
  apply decide_eq_decide.mpr
  cases i with
  | zero => simp [room]
  | succ i =>
    have hj : i < qs.length := (show i < t from hi).trans_eq e.length.symm
    have hc := e.cells i hj
    have hp := (h qs[i] (List.getElem_mem hj)).two_le
    have hb : 0 < b := by
      by_contra! hu
      rw [show b = 0 by omega,mul_zero,pow_zero] at hc
      omega
    have hg := grow ((Nat.mul_le_mul_left b hi).trans e.space)
    have hl : room b k i ≤ k := Nat.sub_le _ _
    omega

theorem portPrime_eq (e : Layout b k B t f w qs h) (i : ℕ) (hi : i < t) :
    portPrime b (portAt b k B t f w qs h (i+1)) =
      (fetch (pack b t qs h).data i).val := by
  have hj := hi.trans_eq e.length.symm
  simp only [portPrime,portAt,(image_ports e (i+1) hi).1,(unstack e.cells hj).2]
  exact (fetch_eq (pack_spec b qs h e.length.le).1 i hj).2.symm

theorem advance_boundary (hk : b*(i+1) ≤ k) :
    advance (cursorWidth k) (boundary b k (i+1)).val b =
      (boundary b k i,cursorWidth k) := by
  have he : (boundary b k (i+1)).val+b = room b k i := by rw [boundary_val,grow hk]
  have hw : k < 2^cursorWidth k := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
  have hu := he.trans_lt ((show room b k i ≤ k from Nat.sub_le _ _).trans_lt hw)
  exact (advance_spec hu).1.trans (congrArg (fun x => (narrow (cursorWidth k) x,cursorWidth k)) he)

theorem portStep_eq (e : Layout b k B t f w qs h) (i : ℕ) (hi : i < t)
    (hp : (portPrime b (portAt b k B t f w qs h (i+1))).Prime) :
    portStep b B (unpriced f) (portAt b k B t f w qs h (i+1)) hp =
      (portAt b k B t f w qs h i,stepCost k) := by
  let s := portAt b k B t f w qs h (i+1)
  let p := fetch (pack b t qs h).data i
  let q : Entry := ⟨portPrime b s,hp⟩
  have eq : q = p := Subtype.ext (portPrime_eq e i hi)
  have ha := advance_boundary ((Nat.mul_le_mul_left b (show i+1 ≤ t from hi)).trans e.space)
  have hv := tick_liveAt e.length e.fits i hi
  rw [tick_succ _ _ _ _ _ i (liveAt_fields e.fits (i+1) hi).1] at hv
  have hm := pairStep_eq b B (unpriced f) p (liveAt b k B t f w qs h (i+1))
    (narrow (cursorWidth t) i)
  rw [Option.some.inj hv] at hm
  have hw (j : ℕ) : (imageAt b k B t f w qs h j).2 = (liveAt b k B t f w qs h j).work := rfl
  change portBody b B (unpriced f) s q (unpackPort s.1 s.2.1) = _
  rw [eq]
  have mux : 4*(2*k*cursorWidth k) + 2*(2*k*cursorWidth k) = 6*(2*k*cursorWidth k) := by ring
  have cols : 2*(2*k) + 2*(2*k) = 4*(2*k) := by ring
  simp only [portBody,s,portAt,hw,(image_ports e (i+1) hi).1,ha,hm,
    (unstack e.cells (hi.trans_eq e.length.symm)).1,(image_ports e i hi.le).2,mux,cols]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (hw i).symm)) rfl

end DyadicRank.Radix.PrimeTape.Overlay
