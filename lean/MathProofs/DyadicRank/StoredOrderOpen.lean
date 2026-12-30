import MathProofs.DyadicRank.StoredOrderScan
import MathProofs.DyadicRank.StoredInputImage

/-! A checked permutation, constructed from the decoded list alone.
Capacity is a precondition. No permutation or proof of permutation is
passed to the reader. The same bank still carries the graph. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Batch (lt_two_pow)
open StoredInput (size width read Image order_room)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e : ℕ} {d : Bank} {o : Order (Fin n)} {N : Route.Input n}

def make (xs : List (Fin n)) (h : xs.length = n ∧ xs.Nodup) : Order (Fin n) :=
  ⟨xs,h.2,Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h.2,h.1,Fintype.card_fin])⟩

def parse (n e : ℕ) (d : Bank) (hd : size n e ≤ d.size) : Option (Order (Fin n)) × Bank × ℕ :=
  let x := read n e d
  let t := validate (width n e) (MomentStream.size n e) x.1 d
  let y := if h : t.1 = true then
    some (make x.1 ((validate_spec x.1 ((order_room n e).trans hd)
      ((order_room n e).trans_lt (lt_two_pow _))).1.mp h))
    else none
  (y,t.2.1,x.2+t.2.2)

theorem parse_spec (hd : size n e ≤ d.size) :
    let x := read n e d
    let z := parse n e d hd
    (z.1.isSome = true ↔ x.1.length = n ∧ x.1.Nodup) ∧
      (∀ o ∈ z.1, o.vertices = x.1) ∧
      Window (MomentStream.size n e) (MomentStream.size n e+n) d z.2.1 ∧
      z.2.2 = x.2 + cost (width n e) n x.1.length := by
  obtain ⟨he,hw,hc⟩ := validate_spec (read n e d).1 ((order_room n e).trans hd)
    ((order_room n e).trans_lt (lt_two_pow _))
  dsimp only [parse]
  refine ⟨?_,?_,hw,congrArg _ hc⟩
  · split
    · rename_i h
      exact ⟨fun _ => he.mp h,fun _ => rfl⟩
    · rename_i h
      exact ⟨by simp,fun hv => (h (he.mpr hv)).elim⟩
  · split
    · intro u hu
      obtain rfl := Option.mem_some_iff.mp hu
      rfl
    · simp

def fee (n e : ℕ) := StoredInput.price n e + cost (width n e) n n

theorem open_spec (h : Image o N d) (hd : size n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := parse n e d hd
    z.1 = some o ∧ MomentStream.Encoded N z.2.1 ∧ z.2.1.size = d.size ∧ z.2.2 = fee n e := by
  obtain ⟨hv,he,hw,hc⟩ := parse_spec hd
  rw [StoredInput.read_spec h,Arena.length_eq] at hv hc
  rw [StoredInput.read_spec h] at he
  refine ⟨?_,StoredInput.keep_raw h hw,hw.size,hc⟩
  have hs := hv.mpr ⟨rfl,o.nodup⟩
  cases eq : (parse n (Arena.entries N) d hd).1 with
  | none => simp [eq] at hs
  | some u =>
    have ht : u.vertices = o.vertices := he u (by rw [eq]; rfl)
    cases u
    cases o
    simp only at ht
    cases ht
    rfl

end DyadicRank.StoredOrder
