import MathProofs.DyadicRank.MomentControl
import MathProofs.DyadicRank.MomentTraffic
import MathProofs.DyadicRank.PanelInputs

/-! Fast path leaves on a single opened store. The table setup is a
per-prime charge, outside the signed recurrence. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier Sparse
variable {n q r : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

def leafBound (n d B α r k m j : ℕ) :=
  let R := width d r k
  let walk := ⌈(n:ℝ)*traversalRate d j R w * rate B⌉₊
  (m*n*pathRate d r R * opColumns B + walk)*factor B α + 2*(2^d-1)*selectFee n R j

def leaf (B α : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (diag : Bool) (ks : List (List (Fin n → ZMod q))) (u v : Fin n → ZMod q) :=
  let z := visit n B diag ks u v (depth o) o.vertices (stored o t)
  let c := controls n ks (depth o) (stored o t)
  (z.1.val,((ks.map (chainCost o t)).sum * opColumns B + z.2)*factor B α + c)

omit [Fact q.Prime] in
/-- The returned charge covers the path operations, all word transfers
of the stated arithmetic schedule, and the padded controller pass. -/
theorem leaf_traffic (B α : ℕ) (hb : 1 ≤ B) (t : Store (Fin n) (ZMod q) (depth o))
    (diag : Bool) (ks : List (List (Fin n → ZMod q))) (u v : Fin n → ZMod q) :
    let k := (ks.map (chainCost o t)).sum
    let z := visit n B diag ks u v (depth o) o.vertices (stored o t)
    let m := visitMoves diag ks u v (depth o) o.vertices (stored o t)
    k*opColumns B + z.2 + (3*k+m)*(B+α+1) + controls n ks (depth o) (stored o t) ≤
      (leaf B α o t diag ks u v).2 := by
  intro k z m
  have ht := visitMoves_le n hb diag ks u v (depth o) o.vertices (stored o t)
  exact Nat.add_le_add_right (traffic_le B α _ _ (addMoves (scalarMoves_le B k) ht)) _

theorem leaf_le (B α : ℕ) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (diag : Bool) (ks : List (List (Fin n → ZMod q))) (u v : Fin n → ZMod q)
    (k : ℕ) (hk : ∀ ws ∈ ks, ws.length ≤ k) :
    (leaf B α o t diag ks u v).2 ≤ leafBound n (depth o) B α r k (internal ks) ks.length := by
  let R := width (depth o) r k
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf (ws) (h : ws ∈ ks) : width (depth o) r ws.length ≤ R :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (hk ws h)) _
  have hc := chainSum_le o t ks r R ht hf
  have ha : ∀ ws ∈ ks, Fits R (depth o) (stored o t ws) := fun ws h =>
    weaken (flip_fits (chain_fits o t ws r ht)) (hf ws h)
  have hz := visit_le n B diag ks u v (depth o) o.vertices (stored o t) hR
    (Nat.le_pow_clog (by decide) _) ha
  have hu := controls_le n ks (depth o) (stored o t) hR ha
  rw [Arena.length_eq] at hc hz
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
    (Nat.cast_le.mp (hz.trans (Nat.le_ceil _))))) hu

theorem leaf_spec (B α : ℕ) (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (t : Store (Fin n) (ZMod q) (depth o)) (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (edge (ZMod q) N) (depth o) o.vertices t)
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Fin n → ℤ)
    (k : ℕ) (hk : ∀ ws ∈ ks, ws.length ≤ k) :
    let y := leaf B α o t diag (ks.map (liftPath (ZMod q)))
      (fun x => (u x : ZMod q)) (fun x => (v x : ZMod q))
    y.1 = (masked diag N ks u v : ZMod q).val ∧
    y.2 ≤ leafBound n (depth o) B α r k (internal ks) ks.length := by
  constructor
  · have hs : o.vertices.length ≤ n := (Arena.length_eq o).le
    have hv := visit_ok hq hl diag (ks.map (liftPath (ZMod q)))
      (fun x => (u x : ZMod q)) (fun x => (v x : ZMod q)) (depth o) o.vertices (stored o t) hs
    simp only [leaf,hv,count_cast _ diag o N t he 1 ks u v]
  · have hf : ∀ ws ∈ ks.map (liftPath (ZMod q)), ws.length ≤ k := by
      intro ws hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      simpa only [liftPath,List.length_map] using hk a ha
    have hc := leaf_le (o := o) B α t ht hr diag _ (fun x => (u x : ZMod q))
      (fun x => (v x : ZMod q)) k hf
    simpa only [internal,List.map_map,Function.comp_def,liftPath,List.length_map] using hc

theorem bits_spec {b : ℕ} (n : ℕ) (hq : q ≤ 2^b) :
    q ≤ 2^bits n b ∧ searchLimit (n+18) ≤ 2^bits n b ∧ 1 ≤ bits n b := by
  have hu : q ≤ 2^bits n b := hq.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hv : searchLimit (n+18) ≤ 2^bits n b :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  refine ⟨hu,hv,?_⟩
  have := (Fact.out : q.Prime).two_le
  by_contra! h
  rw [show bits n b = 0 by omega,pow_zero] at hu
  omega

end DyadicRank.MomentGrid
