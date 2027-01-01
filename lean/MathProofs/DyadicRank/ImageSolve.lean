import MathProofs.DyadicRank.ArenaCost
import MathProofs.DyadicRank.StreamCRT

/-! Endpoints for the field sieve on a packed, shared host. The price
below counts input reductions, sieve arithmetic outside the leaves and
the mixed-radix reconstruction. Division has its own separate counter. -/
noncomputable section
namespace DyadicRank.WordSieve
open scoped Classical
open Sieve
variable {n : ℕ}

theorem from_lists (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    let a := Arena.compile o N
    let z := solve (Arena.restore n a) o R M u v w
    z.1 = (∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin p → Fin n, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0) ∧
    z.2 ≤ rounds n M p * unitPrice n M p + wide n M p ∧
    Arena.sizeBits a ≤ (2*Arena.setup n (Arena.entries N)+3)*Arena.word n (Arena.entries N) := by
  obtain ⟨he,hc⟩ := solve_spec (Arena.compiled o N).1 hn R M u v w hm hu hv hw
  exact ⟨he.trans (literal o N hn R M u v w hm hu hv hw),hc,(Arena.compiled o N).2⟩

def divideCopies (a : Arena.Image n) (o : Order (Fin n)) (R p : ℕ) :=
  let z := solve a o R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs

theorem divideCopies_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) (hp : 3 ≤ p) :
    divideCopies (Arena.restore n (Arena.compile o N)) o R p =
      ((edgeSets (fun x => (N x).toFinset) p).card,0,
        inputBits n p * (Nat.clog 2 (2*p.factorial)+1)) := by
  have h : small 1 (fun _ : Fin n => 1) := by simp [small]
  rw [divideCopies,(solve_spec (Arena.compiled o N).1 hn R 1 _ _
    (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)).1]
  simpa only [finish,numerator,Fintype.card_fin] using finish_spec o N hn hs R p hp

end DyadicRank.WordSieve
