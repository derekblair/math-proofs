import MathProofs.DyadicRank.GridOutput
import MathProofs.DyadicRank.InverseRam

/-! A projection with a persistent destination below the scratch base.
The reduced rectangle, inverse, and grid use one array. The cropped
inverse is a view below the tile slots. All nested products use the
same driver and reuse the tail of the projection frame. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open Matrix BufferStack

def gridBase (base x s : ℕ) := base + 2*x*s + (2^Nat.clog 2 s)^2

theorem room (base x s : ℕ) :
    base+x*s ≤ gridBase base x s ∧ gridBase base x s ≤ base+peak (projectionPlan x s) := by
  dsimp only [gridBase,projectionPlan]
  rw [peak]
  rw [mul_assoc 2 x s]
  omega

variable {I J : Type} [Fintype I] [Fintype J] {q : ℕ}

/-- Read each right tile from the current inverse in the array. -/
def applyGrid (K : Driver) (I : Type) [Fintype I] (B t out base : ℕ) (U : Input J J q)
    (a : Mem) : Mem × ℕ :=
  let d := Fintype.card J
  if hd : 0 < d then
    execute K B t out (gridBase base (Fintype.card I) d) hd (residues I J q base) U a
  else (a,0)

theorem applyGrid_spec (S B t out base : ℕ) (U : Input J J q) (a : Mem)
    (hc : Ready (gridBase base (Fintype.card I) (Fintype.card J)) U)
    (hx : Fintype.card J ≤ Fintype.card I) (ho : out+area I J ≤ base)
    (hs : base+peak (projectionPlan (Fintype.card I) (Fintype.card J)) ≤ a.size) :
    let u := applyGrid (driver S B q t) I B t out base U a
    let top := base+peak (projectionPlan (Fintype.card I) (Fintype.card J))
    (∃ b, Change base top a b ∧ Change out (out+area I J) b u.1) ∧
      (Fintype.card J ≤ S → InRange (IsResidue S B q) out (out+area I J) u.1) ∧
      (residues I J q out u.1,u.2) =
        blocked (prepare S B q t) B t (Fintype.card J) (residues I J q base a) (U a) := by
  by_cases hd : 0 < Fintype.card J
  · let z := gridBase base (Fintype.card I) (Fintype.card J)
    have hz : base+area I J ≤ z := (room base _ _).1
    have hl : base ≤ z := (Nat.le_add_right _ _).trans hz
    have ht := grid_fits base _ _ hd hx
    obtain ⟨⟨b,eb,ew⟩,hraw,r⟩ := execute_spec S B t out z hd (residues I J q base)
      U a (residues_ready hz) hc (ho.trans hl) (ht.trans hs)
    simp only [applyGrid,dite_eq_left hd]
    exact ⟨⟨b,eb.widen hl ht,ew⟩,hraw,r⟩
  · simp only [applyGrid,dite_eq_right hd,blocked]
    refine ⟨⟨a,Change.refl _ _ _,Change.refl _ _ _⟩,?_,Prod.ext ?_ rfl⟩
    · intro _ k hl hh
      rw [area,show Fintype.card J = 0 by omega,mul_zero,add_zero] at hh
      omega
    funext i j
    exact (hd (Fintype.card_pos_iff.mpr ⟨j⟩)).elim

def inverseBase (base x s : ℕ) := base+2*x*s

def nestedBase (base x s : ℕ) := gridBase base x s + triples x s*s^2 + 2*s^2

theorem inverse_room (base x s : ℕ) :
    base+x*s ≤ inverseBase base x s ∧
    inverseBase base x s+(2^Original.depth s s)^2 = gridBase base x s ∧
    gridBase base x s ≤ nestedBase base x s ∧
    nestedBase base x s+peak (inversePlan (Original.depth s s)) ≤
      base+peak (projectionPlan x s) := by
  dsimp only [inverseBase,nestedBase,gridBase,projectionPlan,Original.depth]
  rw [max_self,peak,peak,mul_assoc 2 x s]
  omega

theorem rect_stable {base z : ℕ} (h : base+area I J ≤ z) :
    Line.Stable z (getRect I J base) := by
  intro a b u e
  funext i j
  have hi : (Cache.index I J (i,j)).val < area I J := (Cache.index I J (i,j)).isLt
  simp only [getRect,e.same (base+(Cache.index I J (i,j)).val) (by omega)]

def selected (s : Finset I) (base : ℕ) (a : Mem) : Matrix s s ℕ :=
  of fun i j => getRect I s base a i.val j

def inverseView (q : ℕ) {d : ℕ} (e : Fin d ≃ J) (z : ℕ) : Input J J q :=
  fun a i j => (readInverse e z a i j : ZMod q)

def projectOn (K : Driver) (B q t k out base : ℕ) (s : Finset I)
    (M : Matrix I s ℤ) (a : Mem) :=
  let b := putRect base (fun _ i j => (Bits.reduce B q k (M i j)).1) a
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z := inverseBase base (Fintype.card I) s.card
  let w := nestedBase base (Fintype.card I) s.card
  let u := invertOn K B q t (Original.depth s.card s.card) (paddedInput e (selected s base)) z w b
  let v := applyGrid K I B t out base (inverseView q e z) u.1
  (v.1,u.2+v.2)

set_option maxHeartbeats 1600000 in
theorem projectOn_spec (S B q t k out base : ℕ) (s : Finset I) (M : Matrix I s ℤ)
    (a : Mem) (ho : out+Fintype.card I*s.card ≤ base)
    (hs : base+peak (projectionPlan (Fintype.card I) s.card) ≤ a.size) :
    let v := projectOn (driver S B q t) B q t k out base s M a
    let top := base+peak (projectionPlan (Fintype.card I) s.card)
    (∃ b, Change base top a b ∧ Change out (out+Fintype.card I*s.card) b v.1) ∧
      (s.card ≤ S → InRange (IsResidue S B q) out (out+Fintype.card I*s.card) v.1) ∧
      (residues I s q out v.1,v.2) = projectBlock (prepare S B q t) B q t k s M := by
  let X : I → s → ℕ := fun i j => (Bits.reduce B q k (M i j)).1
  let b := putRect base (fun _ => X) a
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z := inverseBase base (Fintype.card I) s.card
  let w := nestedBase base (Fintype.card I) s.card
  let m := Original.depth s.card s.card
  let u := invertOn (driver S B q t) B q t m (paddedInput e (selected s base)) z w b
  let U := inverseView q e z
  let top := base+peak (projectionPlan (Fintype.card I) s.card)
  have hd : area I s = Fintype.card I*s.card := by rw [area,Fintype.card_coe]
  obtain ⟨hl,hz,hw,ht⟩ := inverse_room base (Fintype.card I) s.card
  have hlow : base+area I s ≤ z := by rw [hd]; exact hl
  have hzw : z+(2^m)^2 ≤ w := hz.le.trans hw
  have hmid : z ≤ w := (Nat.le_add_right _ _).trans hzw
  have hm : base+area I s ≤ top :=
    hlow.trans (hmid.trans ((Nat.le_add_right _ _).trans ht))
  obtain ⟨eb,rb⟩ := putRect_spec (z := base) (fun _ => X) X (hm.trans hs) (fun _ _ => rfl)
  have hr : getRect I s base b = X := rb
  have hb : b.size = a.size := eb.size
  have hg : Line.Stable w (selected s base) := by
    intro c d h t
    simp only [selected,rect_stable (hlow.trans hmid) t]
  obtain ⟨eu,ru⟩ := solve_read S B q t z w e (selected s base) b hg hzw
    (by rw [hb]; exact ht.trans hs)
  have hu : u.1.size = a.size := eu.size.trans hb
  have hu' : (readInverse e z u.1,u.2) = solve (prepare S B q t) B q t e (selected s base b) := ru
  have hc : Ready (gridBase base (Fintype.card I) (Fintype.card s)) U := by
    rw [Fintype.card_coe]
    intro c d h t
    have hread := readInverse_eq (out := z) e t hz.le
    exact congrArg (fun A : Matrix s s ℕ => fun i j => (A i j : ZMod q)) hread
  obtain ⟨⟨c,ec,ew⟩,hraw,r⟩ := applyGrid_spec S B t out base U u.1 (I := I) hc
    (by rw [Fintype.card_coe]; exact Finset.card_le_univ s)
    (by rw [hd]; exact ho) (by rw [Fintype.card_coe,hu]; exact hs)
  rw [Fintype.card_coe] at ec
  rw [hd] at ew
  rw [hd,Fintype.card_coe] at hraw
  have es : Change base top a u.1 :=
    (eb.widen le_rfl hm).trans (eu.widen ((Nat.le_add_right _ _).trans hlow) ht)
  refine ⟨⟨c,es.trans ec,ew⟩,hraw,?_⟩
  have he := congrArg (fun v : (I → s → ZMod q) × ℕ => (v.1,u.2+v.2)) r
  change (residues I s q out (applyGrid (driver S B q t) I B t out base U u.1).1,
    u.2+(applyGrid (driver S B q t) I B t out base U u.1).2) = _
  refine he.trans ?_
  have hrow : residues I s q base u.1 = fun i j => (X i j : ZMod q) := by
    have hr' : getRect I s base u.1 = X := (rect_stable hlow eu).trans hr
    funext i j
    rw [residues,hr']
  have hgram : selected s base b = (of X).submatrix (fun i : s => i.val) id := by
    ext i j
    simp only [selected,of_apply,hr,submatrix_apply,id_eq]
  rw [hgram] at hu'
  -- Transport the cropped inverse and its charge through the same grid call.
  have hproj := congrArg (fun p : Matrix s s ℕ × ℕ =>
    let v := blocked (prepare S B q t) B t s.card (fun i j => (X i j : ZMod q))
      (fun i j => (p.1 i j : ZMod q))
    (v.1,p.2+v.2)) hu'
  simp only [hrow,Fintype.card_coe,projectBlock,hold_eq]
  exact hproj

end DyadicRank.Shared.Ram
