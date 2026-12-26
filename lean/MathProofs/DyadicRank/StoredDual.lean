import MathProofs.DyadicRank.Denominators
import MathProofs.DyadicRank.StoredCount
import Mathlib.Algebra.DualNumber

/-! Lift only the host factors from a good characteristic. The stored
traversal then accepts arbitrary dual weights without a pivot test or
division in the dual ring. -/
noncomputable section
namespace DyadicRank.Hier
open Sparse
variable {V K L : Type} [CommRing K] [CommRing L]

def mapStrip (f : K →+* L) (a : Strip V K) : Strip V L :=
  a.map fun p => (fun x => f (p.1 x), fun y => f (p.2 y))

theorem map_entry (f : K →+* L) (a : Strip V K) (x y : V) :
    entry (mapStrip f a) x y = f (entry a x y) := by
  induction a with
  | nil => simp [entry, mapStrip]
  | cons p a ih =>
    simp only [entry, mapStrip, List.map_cons, List.sum_cons, map_add, map_mul] at *
    rw [ih]

def mapStore (f : K →+* L) : (d : ℕ) → Store V K d → Store V L d
  | 0, a => fun x y => f (a x y)
  | d+1, a =>
    ⟨mapStore f d a.ll, mapStore f d a.rr, mapStrip f a.lr, mapStrip f a.rl⟩

theorem map_fits (f : K →+* L) (r d : ℕ) (a : Store V K d) (h : Fits r d a) :
    Fits r d (mapStore f d a) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    simp only [mapStore, Fits, mapStrip, List.length_map]
    exact ⟨h.1,h.2.1,ih _ h.2.2.1,ih _ h.2.2.2⟩

variable [DecidableEq V]

theorem map_holds (f : K →+* L) (N : V → List V) (d : ℕ) (vs : List V) (a : Store V K d)
    (h : Holds (edge K N) d vs a) : Holds (edge L N) d vs (mapStore f d a) := by
  have he (x y : V) : f (edge K N x y) = edge L N x y := by simp [edge, apply_ite f]
  induction d generalizing vs with
  | zero => exact fun x hx y hy => (congrArg f (h x hx y hy)).trans (he x y)
  | succ d ih =>
    obtain ⟨hl,hr,hx,hy⟩ := h
    simp only [mapStore, Holds]
    refine ⟨ih _ _ hl, ih _ _ hr, ?_, ?_⟩
    · intro x ha y hb
      rw [map_entry, hx x ha y hb, he]
    · intro x ha y hb
      rw [map_entry, hy x ha y hb, he]

variable [Fintype V]

def dualHost (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) :=
  mapStore (algebraMap (ZMod p) (DualNumber (ZMod p))) (depth o)
    (buildOver (ZMod p) N (depth o) o.vertices)

theorem dual_fits (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) (r : ℕ)
    (h : bounded (host N) r (depth o) o.vertices) :
    Fits r (depth o) (dualHost p o N) :=
  map_fits _ _ _ _ (over_fits _ _ _ _ _ h)

theorem dual_count (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V)
    (hg : p.Coprime (common N (depth o) o.vertices)) (R : ℕ) (diag : Bool)
    (ks : List (List (V → DualNumber (ZMod p)))) (u v : V → DualNumber (ZMod p)) :
    count R diag ks u v (depth o) o.vertices (stored o (dualHost p o N)) =
      ∑ x, ∑ y, if diag = true ∨ x ≠ y then
        u x * v y * (ks.map fun ws => kernel (edge (DualNumber (ZMod p)) N) ws x y).prod
      else 0 := by
  have ha : Holds (edge (DualNumber (ZMod p)) N) (depth o) o.vertices (dualHost p o N) :=
    map_holds _ N _ _ _ (build_mod _ _ _ p hg)
  rw [count_eq _ _ _ _ _ (kernel (edge (DualNumber (ZMod p)) N)) _ _ _ o.nodup
    (fun _ => stored_kernel _ _ _ _ ha), o.covers]
  rfl

end DyadicRank.Hier
