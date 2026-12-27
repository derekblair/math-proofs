import MathProofs.DyadicRank.ReservationLoad
import MathProofs.DyadicRank.ReservationSpace
import MathProofs.DyadicRank.ForwardEmpty

/-! An alternative to borrowing dirty banks. Request exactly the
measured lengths and initialize every word. The empty vertex type
requires no choice of a dummy vertex. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Packed (headWidth dataWidth headBits imageCount)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def fresh (s : Lengths n) : Banks n :=
  if h : 0 < n then
    let x : Fin n := ⟨0,h⟩
    let k := Packed.packHead (n := n) ((x,x),Arena.narrow _ 0)
    ⟨⟨Array.replicate s.heads.val k,Array.replicate s.data.val x⟩,
      by simpa using s.heads.isLt,
      by simpa using s.data.isLt⟩
  else ⟨⟨#[],#[]⟩,by change 0 < 2^headWidth n; positivity,
    by change 0 < 2^dataWidth n; positivity⟩

theorem fresh_sizes (N : Input n) (p : ℕ) :
    let a := fresh (request N p)
    a.table.headers.size = (eligible N p).card ∧ a.table.images.size = imageCount N p := by
  by_cases h : 0 < n
  · obtain ⟨_,he,hu,_⟩ := measure_spec N p
    simp [fresh,h,request,he,hu]
  · have hz : n = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt h)
    have he : (eligible N p).card = 0 := by
      have hb : (eligible N p).card ≤ n*n := by
        simpa only [Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (eligible N p)
      exact Nat.eq_zero_of_le_zero (hb.trans_eq (show n*n = 0 by rw [hz,zero_mul]))
    simp [fresh,h,Forward.empty_images he,he]

theorem fresh_enough (N : Input n) (p : ℕ) : Enough (fresh (request N p)) N p :=
  ⟨(fresh_sizes N p).1.ge,(fresh_sizes N p).2.ge⟩

theorem fresh_space (N : Input n) (p : ℕ) :
    let z := output (fresh (request N p)) N p
    Packed.payloadBits n z.heads.data.size z.data.data.size = Forward.destination N p := by
  have h := output_spec (fresh_enough N p)
  obtain ⟨he,hu⟩ := fresh_sizes N p
  dsimp only
  rw [h.heads.size,h.data.size,he,hu,Forward.destination_eq]

def provision (n e u : ℕ) :=
  cursorWidth n + 1 + 4 + e*transfer (headWidth n) (headBits n) +
    u*transfer (dataWidth n) (cursorWidth n)

theorem provision_eq (n e u : ℕ) :
    let g := cursorWidth n
    provision n e u = g+5+e*(7*g+1)+u*(4*g+1) := by
  simp only [provision,transfer,headWidth,headBits,dataWidth]
  ring

theorem provision_le (N : Input n) (hp : 0 < p) :
    provision n (eligible N p).card (imageCount N p) ≤ provision n (walks N/p) (walks N) := by
  obtain ⟨he,hu⟩ := Packed.counts_degree N hp
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)
    (Nat.mul_le_mul_right _ hu)

end DyadicRank.Sieve.Pinned.Discovery.Reservation
