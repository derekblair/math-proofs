import MathProofs.DyadicRank.Barrel
import MathProofs.DyadicRank.OverlaySpace

/-! Full-word ports for the shared prime stack. The boundary word
selects the same distance in both cuts or both joins. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {a b k B i t L : ℕ}

/-- Value, modulus and stack, followed by bit selectors and columns. -/
def unpackPort (d : Word a) (p : Word (2*k)) :=
  let l := Barrel.cut (2*k) d p.val
  let r := Barrel.cut (2*k) d l.1.2
  ((l.1.1,r.1.1,r.1.2),l.2.1+r.2.1,l.2.2+r.2.2)

def packPort (k : ℕ) (d : Word a) (x m u : ℕ) :=
  let r := Barrel.paste (2*k) d m u
  let l := Barrel.paste (2*k) d x r.1
  (narrow (2*k) l.1,r.2.1+l.2.1,r.2.2+l.2.2)

theorem port_pair (d : Word a) {x m u : ℕ} (hx : x < 2^d.val) (hm : m < 2^d.val)
    (ht : x + 2^d.val*(m + 2^d.val*u) < 2^(2*k)) :
    let p := narrow (2*k) (x + 2^d.val*(m + 2^d.val*u))
    unpackPort d p = ((x,m,u),4*(2*k*a),2*(2*k)) ∧
    packPort k d x m u = (p,2*(2*k*a),2*(2*k)) := by
  let r := m + 2^d.val*u
  let y := x + 2^d.val*r
  have hy : y < 2^(2*k) := ht
  have hr : r < 2^(2*k) :=
    (Nat.le_mul_of_pos_left r (by positivity : 0 < 2^d.val)).trans_lt
      ((Nat.le_add_left (2^d.val*r) x).trans_lt hy)
  have hp : 0 < 2^d.val := by positivity
  have hl : y / 2^d.val = r ∧ y % 2^d.val = x := (Nat.div_mod_unique hp).mpr ⟨rfl,hx⟩
  have hh : r / 2^d.val = u ∧ r % 2^d.val = m := (Nat.div_mod_unique hp).mpr ⟨rfl,hm⟩
  constructor
  · change unpackPort d (narrow (2*k) y) = _
    have firstCut : Barrel.cut (2*k) d (narrow (2*k) y).val =
        ((x,r),2*(2*k*a),2*k) := by
      rw [narrow_ok _ _ hy,Barrel.cut_spec d hy,hl.1,hl.2]
    have secondCut : Barrel.cut (2*k) d r = ((m,u),2*(2*k*a),2*k) := by
      rw [Barrel.cut_spec d hr,hh.1,hh.2]
    have selectors : 2*(2*k*a) + 2*(2*k*a) = 4*(2*k*a) := by ring
    have columns : 2*k + 2*k = 2*(2*k) := by ring
    simp only [unpackPort,firstCut,secondCut,selectors,columns]
  · have h1 := Barrel.paste_spec (n := 2*k) (x := m) (y := u) d hr
    have h2 := Barrel.paste_spec d ht
    simp only [packPort,h1,h2]
    congr 2 <;> ring

/-- The two joins produce precisely the existing stored word. -/
theorem port_store (s : Live W L k) (d : Word a) {u : ℕ} (hd : d.val = room b k i)
    (hk : b*i ≤ k) (hu : u < 2^(2*(b*i)))
    (hx : s.value.val < 2^room b k i) (hm : s.modulus.val < 2^room b k i) :
    let p := (store (room b k i) u s).1
    unpackPort d p = ((s.value.val,s.modulus.val,u),4*(2*k*a),2*(2*k)) ∧
    packPort k d s.value.val s.modulus.val u = (p,2*(2*k*a),2*(2*k)) := by
  let j := room b k i
  have he : s.value.val + 2^j*s.modulus.val < 2^(2*j) := by
    rw [two_mul]
    exact block_lt hx hm
  have ht := block_lt he hu
  rw [partition hk] at ht
  have hw : s.value.val + 2^d.val*(s.modulus.val + 2^d.val*u) =
      s.value.val + 2^j*s.modulus.val + 2^(2*j)*u := by
    rw [show d.val = j from hd,two_mul,pow_add]
    ring
  have hp := port_pair (k := k) (u := u) d (hd.symm ▸ hx : s.value.val < 2^d.val)
    (hd.symm ▸ hm : s.modulus.val < 2^d.val) (hw.trans_lt ht)
  rw [hw] at hp
  unfold j at he hp
  simpa only [store,Arena.encode,narrow_ok _ _ he] using hp

/-- One address denotes the current field width. It replaces the
prime index, so it has to hold k itself at the final test. -/
def boundary (b k i : ℕ) := narrow (cursorWidth k) (room b k i)

theorem boundary_val (b k i : ℕ) : (boundary b k i).val = room b k i :=
  narrow_ok _ _ ((Nat.sub_le k (b*i)).trans_lt
    (show k < 2^cursorWidth k from Nat.le_pow_clog (by decide : 1 < 2) (k+1)))

theorem boundary_bits (k : ℕ) : cursorWidth k + 2*k ≤ 3*k := by
  have h : cursorWidth k ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k))
  omega

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem image_ports (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    let s := liveAt b k B t f w qs h i
    let p := (imageAt b k B t f w qs h i).1
    let d := boundary b k i
    unpackPort d p = ((s.value.val,s.modulus.val,stack b qs i),4*(2*k*cursorWidth k),2*(2*k)) ∧
    packPort k d s.value.val s.modulus.val (stack b qs i) =
      (p,2*(2*k*cursorWidth k),2*(2*k)) := by
  have hk := (Nat.mul_le_mul_left b hi).trans e.space
  have hu := stack_lt e.cells i (hi.trans_eq e.length.symm)
  obtain ⟨_,hm,hx,_⟩ := liveAt_fields e.fits i hi
  exact port_store (liveAt b k B t f w qs h i) _ (boundary_val b k i) hk hu
    (hx.trans_lt (e.cuts i hi).2) (hm.trans_lt (e.cuts i hi).1)

end DyadicRank.Radix.PrimeTape.Overlay
