import MathProofs.DyadicRank.StoredTrafficRound

/-! At every suffix, mixed-radix width bounds prevent truncation of
both the product and the current values. No oracle for later widths
is an argument of the packed transition or of the shift controller. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word)
open StoredJet (Site)
open Radix.Joint (Feed Good scan scan_width scan_cons dispatch dispatch_prime start sweep sweep_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {W : Type} {n p k l b B H C t : ℕ} {a : Bank}
  {qs : List ℕ} {ok : W → Prop} {f : Feed (Site n p) W} {w : W} {z : Site n p → ℤ}

theorem scan_spec (ha : l+(2+p)*n*k ≤ a.size) (hw : ok w)
    (hc : qs.Pairwise Nat.Coprime) (hk : qs.prod < 2^k) (hB : B < 2^k)
    (hf : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩) :
    Holds l qs.length a
      (qs.foldr (dispatch (step l b k B f)) (beginState l n p k w a)) (scan b k B f w qs) := by
  induction qs with
  | nil =>
    rw [List.prod_nil] at hk
    exact begin_spec w ha hk
  | cons q qs ih =>
    obtain ⟨_,hm,hx⟩ := scan_width (b := b) (B := B) hw hc hk hB hf
    have hp := (hf q List.mem_cons_self).1
    rw [List.prod_cons] at hk
    have ht := (Nat.le_mul_of_pos_left qs.prod hp.pos).trans_lt hk
    have hu := ih (List.pairwise_cons.mp hc).2 ht (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    rw [scan_cons _ _ _ _ _ _ hp] at hm hx ⊢
    rw [List.foldr_cons,dispatch_prime _ q hp,List.length_cons]
    exact step_spec b B f ⟨q,hp⟩ ha hu hm (fun i => (hx i).1.trans hm)

theorem sweep_spec (ha : l+(2+p)*n*k ≤ a.size) (hw : ok w)
    (hc : qs.Pairwise Nat.Coprime) (hk : qs.prod < 2^k) (hB : B < 2^k)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t)
    (hf : ∀ q ∈ qs, ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩) (old : Word (b*t)) :
    Holds l t a (sweep (step l b k B f) (beginState l n p k w a) h hb ht old)
      (sweep (Radix.Joint.update b k B f) (start (Site n p) w) h hb ht old) := by
  subst t
  rw [sweep_eq,sweep_eq]
  exact scan_spec (b := b) ha hw hc hk hB (fun q hq => ⟨h q hq,hb q hq,hf q hq⟩)

end DyadicRank.StoredTraffic
