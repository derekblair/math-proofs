import MathProofs.DyadicRank.StoredBankStrip
import MathProofs.DyadicRank.StoredHitHost

/-! Consume the four fields of each routed split. No input graph is
passed through the recursion. Both scratch banks flow in postorder. -/
noncomputable section
namespace DyadicRank.StoredBank
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (fees)
open Batch (bits)
open StoredHead (capacity)
open StoredHit (width strips)
open StoredStream (clean)
open Route (Tables route Input)
variable {n b q c k r : ℕ} [Fact q.Prime] {a m s : Bank} {N : Input n}

def visit (H b q c k r : ℕ) (a : Bank) :
    (d : ℕ) → List (Fin n) → Tables n d → Bank → Bank → List (Hier.Strip (Fin n) (ZMod q)) × Bank × Bank × ℕ
  | 0, _, _, m, s => ([],m,s,0)
  | d+1, vs, T, m, s =>
    let l := left vs
    let u := right vs
    let g := visit H b q c k r a d l T.ll m s
    let e := visit H b q c k r a d u T.rr g.2.1 g.2.2.1
    let x := supply H b q c k r T.lr l.toFinset a e.2.1 e.2.2.1
    let y := supply H b q c k r T.rl u.toFinset a x.2.1 x.2.2.1
    (g.1 ++ e.1 ++ [x.1,y.1],y.2.1,y.2.2.1,g.2.2.2+e.2.2.2+x.2.2.2+y.2.2.2)

set_option maxHeartbeats 2200000 in
theorem visit_spec (hq : q ≤ 2^b) (d : ℕ) (vs : List (Fin n))
    (hr : 1 ≤ r) (hk : bounded (Sparse.host N) r d vs)
    (hd : capacity N ≤ a.size)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let H := bits (capacity N)
    let z := visit H b q c k r a d vs (route (clean N) d vs).1 m s
    z.1 = strips q N d vs ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ fees q N d vs * (StoredHead.rate H n+rate A b) := by
  induction d generalizing vs m s with
  | zero => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨hx,hy,hl,hu⟩ := Sparse.split_bounds hk
    obtain ⟨ea,ma,sa,fa⟩ := ih _ hl hm hs
    obtain ⟨ee,me,se,fe⟩ := ih _ hu (hm.trans_eq ma.size.symm) (hs.trans_eq sa.size.symm)
    have wm := ma.trans me
    have ws := sa.trans se
    obtain ⟨ex,mx,sx,fx⟩ := supply_spec hq (left vs) (right vs) hr hx hd (hm.trans_eq wm.size.symm)
      (hs.trans_eq ws.size.symm)
    obtain ⟨ey,my,sy,fy⟩ := supply_spec hq (right vs) (left vs) hr hy hd (hm.trans_eq (wm.trans mx).size.symm)
      (hs.trans_eq (ws.trans sx).size.symm)
    refine ⟨?_,wm.trans (mx.trans my),ws.trans (sx.trans sy),
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add fa fe) fx) fy).trans_eq ?_⟩
    · simp only [route,visit,strips,ey,ex,ee,ea]
    · simp only [fees,add_mul]

end DyadicRank.StoredBank
