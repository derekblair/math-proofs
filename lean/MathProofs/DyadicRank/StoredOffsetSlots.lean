import MathProofs.DyadicRank.StoredOffsetFamily

/-! Stack refinement at word granularity. Each internal frame saves
its offset, then reloads it from the array returned by each child.
Words above the live prefix may be dirty on entry and on return. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Arena (Word)
open Batch (bits)
open StoredJet (Program Site)
open StoredSink (State send Driver)
open StoredSink.Links (plus_size minus_size layers)
open Tape.Formula (slot)
variable {n p k u t d j : ℕ} {P : Program n p}

abbrev Stack (k d : ℕ) := Fin d → Word (bits k)

def Keeps (j : ℕ) (s r : Stack k d) := ∀ i : Fin d, i.val < j → r i = s i

theorem save {s r : Stack k d} (i : Fin d) (a : Frame k u)
    (h : Keeps (i.val+1) (Function.update s i a.base) r) :
    r i = a.base ∧ Keeps i.val s r := by
  constructor
  · rw [h i (Nat.lt_succ_self _),Function.update_self]
  · intro l hl
    rw [h l (by omega),Function.update_of_ne (show l ≠ i by omega)]

def restore (a : Frame k u) (s : Stack k d) (i : Fin d) (h : s i = a.base) :
    Frame k u := ⟨s i,by rw [h]; exact a.room⟩

theorem restore_eq (a : Frame k u) (s : Stack k d) (i : Fin d) (h : s i = a.base) :
    restore a s i h = a := by
  unfold restore
  simp only [h]

set_option maxHeartbeats 1800000 in
def Tree.stack (v : Tree P) (A : ℕ) (a : Frame k P.k) (x : State t)
    (s : Stack k d) (j : ℕ) (h : j+v.peak ≤ d) :
    {z : State t × Stack k d // z.1 = v.run A a x ∧ Keeps j s z.2} := by
  induction v generalizing j x s with
  | leaf v =>
    exact ⟨(v.run A (route a) x,s),rfl,fun _ _ => rfl⟩
  | @plus P Q l r hl hr =>
    rw [peak] at h
    let i : Fin d := ⟨j,by omega⟩
    let b := push a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1
    let y := hl b.1 x (Function.update s i a.base) (j+1) (by omega)
    have hy := save (s := s) i a y.property.2
    let a' := restore a y.val.2 i hy.1
    let c := push a' (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1
    let z := hr c.1 y.val.1 y.val.2 (j+1) (by omega)
    have hz : z.val.2 i = a.base := (z.property.2 i (Nat.lt_succ_self j)).trans hy.1
    let a'' := restore a z.val.2 i hz
    let v := route a'' (slot (Site n p) (P.k+Q.k+1) 0)
    let w := route a'' (slot (Site n p) (P.k+Q.k+1) 1)
    refine ⟨(send A v (.add v w) z.val.1,z.val.2),?_,?_⟩
    · dsimp only [v,w,a'']
      rw [restore_eq,z.property.1,y.property.1]
      dsimp only [c,a']
      rw [restore_eq]
      rfl
    · intro l hl
      exact (z.property.2 l (by omega)).trans (hy.2 l hl)
  | @minus P l hl =>
    rw [peak] at h
    let i : Fin d := ⟨j,by omega⟩
    let b := push a (by decide : 0 ≤ 1) (minus_size P le_rfl).1
    let y := hl b.1 x (Function.update s i a.base) (j+1) (by omega)
    have hy := save (s := s) i a y.property.2
    let a' := restore a y.val.2 i hy.1
    let v := route a' (slot (Site n p) (P.k+1) 0)
    let w := route a' (slot (Site n p) (P.k+1) 1)
    refine ⟨(send A v (.mul v w) (send A w (.const (-1)) y.val.1),y.val.2),?_,hy.2⟩
    dsimp only [v,w,a']
    rw [restore_eq,y.property.1]
    rfl

theorem reduce_stack (a : Fin n) {R : Program (n+n) p} (v : Driver R.code) (A : ℕ)
    (x : State t) (s : Stack (StoredPad.reduce a R).k (layers p)) :
    let u := reduce a v
    let z := u.val.stack A (root (StoredPad.reduce a R).k) x s 0
      ((Nat.zero_add _).trans_le u.property)
    z.val.1 = (Driver.reduce a v).run A id x := by
  intro u z
  rw [z.property.1,Tree.sound,root_eq,Driver.sound]

end DyadicRank.StoredOffset
