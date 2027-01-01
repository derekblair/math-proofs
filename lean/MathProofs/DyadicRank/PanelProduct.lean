import MathProofs.DyadicRank.PanelSolve
import MathProofs.DyadicRank.ExclusionTraffic
import MathProofs.DyadicRank.FermatFrames

/-! The selected archive as a view for the framed exclusion tree. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse
variable {n d p : ℕ} {vs xs ys : List (Fin n)} {N : Input n} {h : Heap n}

/-- Forget the selection metadata but keep the exact arrays and divisor. -/
def payload (u : Panel xs) : Board n xs.toFinset := ⟨u.z.ids,u.divisor,u.coeffs⟩

def view : (d : ℕ) → (vs : List (Fin n)) → Tree d vs → Forest d vs
  | 0, _, _ => ()
  | d+1, vs, f =>
    (view d (left vs) f.1,view d (right vs) f.2.1,payload f.2.2.1,payload f.2.2.2)

theorem view_product (d : ℕ) (vs : List (Fin n)) (f : Tree d vs) :
    product d vs (view d vs f) = divisors d vs f := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih => simp only [view,product,divisors,ih,payload]

theorem payload_bits (α : ℕ) (t : Index h p (panel N xs ys).1) :
    Batch.bits (readInt (payload (chosenRun α h p xs).1).divisor).natAbs ≤
      Nat.clog 2 (limit (Fin n)) * xs.length + 1 := by
  apply Batch.bits_le
  exact (divisor_radius_bound α t).2.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

def panelWeight (n d S : ℕ) := d * Nat.clog 2 (limit (Fin n)) * S + 3 * 2^d - 2

theorem view_weight (α : ℕ) (t : Represents h d p (route N d vs).1) :
    exclusionWeight d vs (view d vs (capture α h d vs p)) ≤ panelWeight n d vs.length := by
  induction d generalizing vs p with
  | zero => simp [exclusionWeight,panelWeight]
  | succ d ih =>
    simp only [Arena.Represents,Route.route] at t
    have hl := ih t.2.1
    have hr := ih t.2.2.1
    have hx := payload_bits α t.2.2.2.1
    have hy := payload_bits α t.2.2.2.2
    simp only [capture,view,exclusionWeight]
    unfold panelWeight at hl hr ⊢
    have eq : (d+1)*Nat.clog 2 (limit (Fin n))*vs.length =
        d*Nat.clog 2 (limit (Fin n))*(left vs).length + d*Nat.clog 2 (limit (Fin n))*(right vs).length +
        (Nat.clog 2 (limit (Fin n))*(left vs).length + Nat.clog 2 (limit (Fin n))*(right vs).length) := by
      rw [← mul_add, ← mul_add, ← List.length_append, join,Nat.succ_mul,add_mul]
    rw [eq,pow_succ]
    have : 0 < 2^d := by positivity
    omega

def formProduct (A d : ℕ) (vs : List (Fin n)) (f : Tree d vs) : ℕ × ℕ :=
  let g := view d vs f
  let r := exclusionRun Fermat.framed d vs g
  let log := exclusionLog d vs g
  (r.1,r.2 + (log.sum + A * log.length) + (2 * 2^d - 1))

theorem formProduct_spec (A α : ℕ) (t : Represents h d p (route N d vs).1) :
    let f := capture α h d vs p
    let W := panelWeight n d vs.length
    (formProduct A d vs f).1 = divisors d vs f ∧
    (formProduct A d vs f).2 ≤ 3*d*Fermat.framedRate W +
      ((4*d+1)*W + A*(10*2^d)) + 2*2^d := by
  intro f W
  let g := view d vs f
  have hw := view_weight α t
  refine ⟨(exclusionRun_spec Fermat.framed d vs g).1.trans (view_product d vs f),
    (exclusionRun_laid Fermat.framed A d vs g).trans
      ((exclusionLaid_le Fermat.framedRate_spec A d vs g).trans ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Fermat.framedRate_spec.mono hw))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)) _

open Hier Sieve
variable {o : Order (Fin n)} {v : Image n}

/-- Form the exclusion product once, before issuing any oracle calls. -/
def formAndScreen (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (v : Image n)
    (M p : ℕ) (u : Radix.Oracle) : ℤ × ℕ :=
  let r := formProduct A (depth o) o.vertices (boards α o v)
  let z := Radix.generate σ (max 1 r.1) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p) u
  (z.1,r.2 + z.2)

open WordSieve in
theorem formAndScreen_spec (σ : PrimeTable.Screening) (A α : ℕ) (e : Ready o N v)
    (M p : ℕ) (u : Radix.Oracle) (z : ℤ) (c : ℕ) (hz : |z| ≤ (bound n M p : ℤ))
    (hu : ∀ q (hp : Nat.Prime q), q.Coprime (divisors (depth o) o.vertices (boards α o v)) →
      Nat.clog 2 q ≤ WordSieve.bits n M p → u q hp = ((z : ZMod q).val,c)) :
    let D := divisors (depth o) o.vertices (boards α o v)
    let d := depth o
    let W := panelWeight n d o.vertices.length
    (formAndScreen σ A α o v M p u).1 = z ∧
    (formAndScreen σ A α o v M p u).2 ≤ 3*d*Fermat.framedRate W +
      ((4*d+1)*W + A*(10*2^d)) + 2*2^d +
      (Radix.requests (bound n M p)*c + setupColumns σ n D M p) := by
  obtain ⟨hv,hc⟩ := formProduct_spec A α e.tree
  have hs := screened_spec σ α e M p u z c hz hu
  unfold screened boards at hs
  simp only [formAndScreen,boards,hv,hs]
  exact ⟨trivial,Nat.add_le_add_right hc _⟩

end DyadicRank.Cache.Slots
