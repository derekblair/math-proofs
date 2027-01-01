import MathProofs.HasseJump.AnnotationMasks
import MathProofs.HasseJump.AnnotationProjection
import MathProofs.HasseJump.OrientTape

/-! # Address lists from numbered vertices and current colour frames

Every row carries a tag as well as its addresses. A positive tag marks
the first question of one leaf. Both panels are read before the fork
joins its frames. The order within each frame is immaterial.
-/

namespace HasseJump.Clique.Verifier.Routes
open Slots.Syntax.Orientation (Frame Displays)

abbrev Pair := ℕ × ℕ
abbrev Rows := List (ℕ × List ℕ)

def select (n : ℕ) (test : Pair → Bool) : List ℕ :=
  ((List.range n ×ˢ List.range n).filter test).map fun e => e.1*n + e.2

def incoming (v : ℕ) (e : Pair) := !(decide (e.1 = v)) && decide (e.2 = v)
def outgoing (v : ℕ) (e : Pair) := !(decide (e.2 = v)) && decide (e.1 = v)

def leaves (n v : ℕ) : Rows :=
  [(v+1,select n (incoming v)),(0,select n (outgoing v))]

def has (us : Frame) (x i : ℕ) := us.any fun a => decide (a.1 = x) && decide (a.2 = i)

def rectangle (us vs : Frame) (ij e : Pair) :=
  has us e.1 ij.1 && has vs e.2 ij.2

def grid (n : ℕ) (cs : List ℕ) (us vs : Frame) : Rows :=
  (cs ×ˢ cs).map fun ij => (0,select n (rectangle us vs ij))

variable {n k : ℕ}

theorem select_eq (q : Test (Fin n)) (f : Pair → Bool)
    (ok : ∀ x y : Fin n, f (x.val,y.val) = q (probe (x,y))) :
    select n f = addresses q := by
  have eq : (List.range n ×ˢ List.range n).filter f =
      ((List.finRange n ×ˢ List.finRange n).filter fun e => q (probe e)).map
        (Prod.map Fin.val Fin.val) := by
    rw [← List.map_coe_finRange_eq_range,HasseTreedepth.List.map_product,List.filter_map]
    exact congrArg (List.map (Prod.map Fin.val Fin.val))
      (List.filter_congr fun e _ => ok e.1 e.2)
  rw [select,eq,List.map_map] <;> rfl

theorem leaves_eq (v : Fin n) (i : Fin k) (ks : List (Fin k)) :
    (leaves n v.val).map Prod.snd = masks ks (.leaf v i) := by
  have left : select n (incoming v.val) = addresses (flag (.leaf v i) v false) := by
    apply select_eq
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [incoming,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq,Fin.val_inj,Fin.val_inj,flag,decide_eq_true_eq]
    simp only [ports,Finset.mem_filter]
    constructor
    · rintro ⟨ne,rfl⟩
      exact ⟨Finset.mem_singleton_self _,x,fun h => ne (Finset.mem_singleton.mp h),
        decide_eq_true rfl⟩
    · rintro ⟨_,u,ne,e⟩
      have eq : (u,v) = (x,y) := of_decide_eq_true e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨fun h => ne (Finset.mem_singleton.mpr h),rfl⟩
  have right : select n (outgoing v.val) = addresses (flag (.leaf v i) v true) := by
    apply select_eq
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [outgoing,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq,Fin.val_inj,Fin.val_inj,flag,decide_eq_true_eq]
    simp only [ports,Finset.mem_filter]
    constructor
    · rintro ⟨ne,rfl⟩
      exact ⟨Finset.mem_singleton_self _,y,fun h => ne (Finset.mem_singleton.mp h),
        decide_eq_true rfl⟩
    · rintro ⟨_,u,ne,e⟩
      have eq : (v,u) = (x,y) := of_decide_eq_true e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨fun h => ne (Finset.mem_singleton.mpr h),rfl⟩
  simp only [leaves,List.map_cons,List.map_nil,left,right,masks,questions]

variable {l r : Term (Fin n) (Fin k)} {us vs : Frame}

theorem has_iff (h : Displays Fin.val l us) (x : Fin n) (i : Fin k) :
    has us x.val i.val = true ↔ x ∈ l.verts ∧ l.color x = i := by
  rw [has,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨y,hy,rfl⟩ := h.origin a ha
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at eq
    obtain ⟨rfl,e⟩ := eq
    exact ⟨hy,e⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨_,h.has x hx,by simp⟩

theorem rectangle_eq (hl : Displays Fin.val l us) (hr : Displays Fin.val r vs)
    (i j : Fin k) :
    select n (rectangle us vs (i.val,j.val)) = addresses (paired l r (i,j)) := by
  apply select_eq
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [rectangle,Bool.and_eq_true,has_iff hl,has_iff hr]
  simp only [paired,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hi⟩,hy,hj⟩
    exact ⟨x,hx,y,hy,hi,hj,decide_eq_true rfl⟩
  · rintro ⟨a,ha,b,hb,hi,hj,e⟩
    have eq : (a,b) = (x,y) := of_decide_eq_true e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨ha,hi⟩,hb,hj⟩

theorem grid_eq (hl : Displays Fin.val l us) (hr : Displays Fin.val r vs)
    (ks : List (Fin k)) :
    (grid n (ks.map Fin.val) us vs).map Prod.snd =
      ((ks ×ˢ ks).map (paired l r)).map addresses := by
  simp only [grid,HasseTreedepth.List.map_product,List.map_map]
  exact List.map_congr_left fun ij _ => rectangle_eq hl hr ij.1 ij.2

end HasseJump.Clique.Verifier.Routes
