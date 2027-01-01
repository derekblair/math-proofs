import MathProofs.DyadicRank.StoredHitStrip

/-! Reuse the same scratch pair across both directions at every
internal node. Record strips in postorder, left before right. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (strip fees)
variable {n b q c k r : ℕ} [Fact q.Prime] {m s : Bank}

def strips (q : ℕ) [Fact q.Prime] (N : Fin n → List (Fin n)) :
    ℕ → List (Fin n) → List (Hier.Strip (Fin n) (ZMod q))
  | 0, _ => []
  | d+1, vs =>
    let l := left vs
    let u := right vs
    strips q N d l ++ strips q N d u ++
      [strip (ZMod q) N l.toFinset u.toFinset,strip (ZMod q) N u.toFinset l.toFinset]

def visit (b q c k r : ℕ) [Fact q.Prime] (N : Fin n → List (Fin n)) :
    ℕ → List (Fin n) → Bank → Bank → List (Hier.Strip (Fin n) (ZMod q)) × Bank × Bank × ℕ
  | 0, _, m, s => ([],m,s,0)
  | d+1, vs, m, s =>
    let l := left vs
    let u := right vs
    let a := visit b q c k r N d l m s
    let e := visit b q c k r N d u a.2.1 a.2.2.1
    let x := panel b q c k r N l.toFinset u.toFinset e.2.1 e.2.2.1
    let y := panel b q c k r N u.toFinset l.toFinset x.2.1 x.2.2.1
    (a.1 ++ e.1 ++ [x.1,y.1],y.2.1,y.2.2.1,a.2.2.2+e.2.2.2+x.2.2.2+y.2.2.2)

set_option maxHeartbeats 2200000 in
theorem visit_spec (hq : q ≤ 2^b) (N : Fin n → List (Fin n)) (d : ℕ) (vs : List (Fin n))
    (hr : 1 ≤ r) (hk : bounded (Sparse.host N) r d vs)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let z := visit b q c k r N d vs m s
    z.1 = strips q N d vs ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ fees q N d vs * rate A b := by
  induction d generalizing vs m s with
  | zero => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨hx,hy,hl,hu⟩ := Sparse.split_bounds hk
    obtain ⟨ea,ma,sa,fa⟩ := ih _ hl hm hs
    obtain ⟨ee,me,se,fe⟩ := ih _ hu (hm.trans_eq ma.size.symm) (hs.trans_eq sa.size.symm)
    have wm := ma.trans me
    have ws := sa.trans se
    obtain ⟨ex,mx,sx,fx⟩ := panel_spec hq N _ _ hr hx (hm.trans_eq wm.size.symm)
      (hs.trans_eq ws.size.symm)
    obtain ⟨ey,my,sy,fy⟩ := panel_spec hq N _ _ hr hy (hm.trans_eq (wm.trans mx).size.symm)
      (hs.trans_eq (ws.trans sx).size.symm)
    refine ⟨?_,wm.trans (mx.trans my),ws.trans (sx.trans sy),
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add fa fe) fx) fy).trans_eq ?_⟩
    · simp only [visit,strips,ey,ex,ee,ea]
    · simp only [fees,add_mul]

end DyadicRank.StoredHit
