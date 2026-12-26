import MathProofs.DyadicRank.GridOutput

/-! A projection with a persistent destination below the scratch base.
The reduced rectangle and all projection tiles use the current array.
The inverse still has its own immutable storage and supplies a read-only
cropped view. No extra copy of that view or of the answer is needed. -/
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

/-- This stage uses an already materialized inverse. Only its current
gathered tile needs a slot in the writable array. -/
def applyGrid (K : Driver) (I : Type) [Fintype I] (B t out base : ℕ) (U : J → J → ZMod q)
    (a : Mem) : Mem × ℕ :=
  let d := Fintype.card J
  if hd : 0 < d then
    execute K B t out (gridBase base (Fintype.card I) d) hd (residues I J q base) (fun _ => U) a
  else (a,0)

theorem applyGrid_spec (S B t out base : ℕ) (U : J → J → ZMod q) (a : Mem)
    (hx : Fintype.card J ≤ Fintype.card I) (ho : out+area I J ≤ base)
    (hs : base+peak (projectionPlan (Fintype.card I) (Fintype.card J)) ≤ a.size) :
    let u := applyGrid (driver S B q t) I B t out base U a
    let top := base+peak (projectionPlan (Fintype.card I) (Fintype.card J))
    (∃ b, Change base top a b ∧ Change out (out+area I J) b u.1) ∧
      (residues I J q out u.1,u.2) =
        blocked (prepare S B q t) B t (Fintype.card J) (residues I J q base a) U := by
  by_cases hd : 0 < Fintype.card J
  · let z := gridBase base (Fintype.card I) (Fintype.card J)
    have hz : base+area I J ≤ z := (room base _ _).1
    have hl : base ≤ z := (Nat.le_add_right _ _).trans hz
    have ht := grid_fits base _ _ hd hx
    have hc : Ready z (fun _ => U) := by intro b c h e; rfl
    obtain ⟨⟨b,eb,ew⟩,r⟩ := execute_spec S B t out z hd (residues I J q base)
      (fun _ => U) a (residues_ready hz) hc (ho.trans hl) (ht.trans hs)
    simp only [applyGrid,dif_pos hd]
    exact ⟨⟨b,eb.widen hl ht,ew⟩,r⟩
  · simp only [applyGrid,dif_neg hd,blocked]
    refine ⟨⟨a,Change.refl _ _ _,Change.refl _ _ _⟩,Prod.ext ?_ rfl⟩
    funext i j
    exact (hd (Fintype.card_pos_iff.mpr ⟨j⟩)).elim

variable [DecidableEq I]

def projectOn (E : Engine) (K : Driver) (B q t k out base : ℕ) (s : Finset I)
    (M : Matrix I s ℤ) (a : Mem) :=
  let b := putRect base (fun _ i j => (Bits.reduce B q k (M i j)).1) a
  let G := of fun (i j : s) => getRect I s base b i.val j
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let u := solve E B q t e G
  let v := applyGrid K I B t out base (fun i j => (u.1 i j : ZMod q)) b
  (v.1,u.2+v.2)

set_option maxHeartbeats 800000 in
theorem projectOn_spec (S B q t k out base : ℕ) (s : Finset I) (M : Matrix I s ℤ)
    (a : Mem) (ho : out+Fintype.card I*s.card ≤ base)
    (hs : base+peak (projectionPlan (Fintype.card I) s.card) ≤ a.size) :
    let v := projectOn (prepare S B q t) (driver S B q t) B q t k out base s M a
    let top := base+peak (projectionPlan (Fintype.card I) s.card)
    (∃ b, Change base top a b ∧ Change out (out+Fintype.card I*s.card) b v.1) ∧
      (residues I s q out v.1,v.2) = projectBlock (prepare S B q t) B q t k s M := by
  let X : I → s → ℕ := fun i j => (Bits.reduce B q k (M i j)).1
  let b := putRect base (fun _ => X) a
  let G := of fun (i j : s) => getRect I s base b i.val j
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let u := solve (prepare S B q t) B q t e G
  let U := fun i j => (u.1 i j : ZMod q)
  have hd : area I s = Fintype.card I*s.card := by rw [area,Fintype.card_coe]
  have hl := room base (Fintype.card I) s.card
  have hm : base + area I s ≤ base+peak (projectionPlan (Fintype.card I) s.card) := by
    rw [hd]; exact hl.1.trans hl.2
  obtain ⟨eb,rb⟩ := putRect_spec (z := base) (fun _ => X) X (hm.trans hs) (fun _ _ => rfl)
  have hr : getRect I s base b = X := rb
  have hb : b.size = a.size := eb.size
  obtain ⟨⟨c,ec,ew⟩,r⟩ := applyGrid_spec S B t out base U b
    (I := I) (by rw [Fintype.card_coe]; exact Finset.card_le_univ s)
    (by rw [hd]; exact ho) (by rw [Fintype.card_coe,hb]; exact hs)
  rw [Fintype.card_coe] at ec
  rw [hd] at ew
  refine ⟨⟨c,(eb.widen le_rfl hm).trans ec,ew⟩,?_⟩
  have he := congrArg (fun v : (I → s → ZMod q) × ℕ => (v.1,u.2+v.2)) r
  change (residues I s q out (applyGrid (driver S B q t) I B t out base U b).1,
    u.2+(applyGrid (driver S B q t) I B t out base U b).2) = _
  refine he.trans ?_
  have hrow : residues I s q base b = fun i j => (X i j : ZMod q) := by
    funext i j
    rw [residues,hr]
  have hgram : G = (of X).submatrix (fun i : s => i.val) id := by
    ext i j
    simp only [G,of_apply,hr,submatrix_apply,id_eq]
  simp only [projectBlock,hold_eq,U,u,hgram,hrow,Fintype.card_coe,e,X,of_apply]

end DyadicRank.Shared.Ram
