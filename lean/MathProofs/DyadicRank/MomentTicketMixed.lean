import MathProofs.DyadicRank.MomentTicketRank

/-! The mixed diagonal preserves every achievable label equality
on symmetric loopless inputs. Restrict that comparison to each
incident set of the original graph. The auxiliary diagonal never
adds an incidence to a ticket batch. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open MomentFusion (plan)
open MomentTwin (Maps Undirected augment mixed canonical canonical_left canonical_right canonical_valid)
open Route (Input)
open Sieve.Pinned (sources)
variable {n d : ℕ} {N : Input n} {D : Fin n → Bool} {C : Maps n}

theorem local_image_le (S : Finset (Fin n)) (f g : Fin n → Fin n)
    (h : ∀ x, f x = f (g x)) : (S.image f).card ≤ (S.image g).card := by
  have hs : S.image f ⊆ (S.image g).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨g x,mem_image_of_mem g hx,(h x).symm⟩
  exact (card_le_card hs).trans card_image_le

theorem mixed_counts (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hv : C.Valid (augment N D)) (a : Fin n) :
    (incoming (plan N) N a).card ≤ (incoming (C.plan (augment N D)) N a).card ∧
    (outgoing (plan N) N a).card ≤ (outgoing (C.plan (augment N D)) N a).card := by
  let B := augment N (mixed N)
  have hl (x : Fin n) : (canonical B).left x = (canonical B).left (C.left x) :=
    (canonical_left B x _).mpr (hu.retains hn (hv.1 x))
  have hr (y : Fin n) : (canonical B).right y = (canonical B).right (C.right y) := by
    have ha := hv.2 y
    rw [(hu.aug D).column,(hu.aug D).column] at ha
    apply (canonical_right B y (C.right y)).mpr
    dsimp only [B]
    rw [(hu.aug (mixed N)).column,(hu.aug (mixed N)).column]
    exact hu.retains hn ha
  exact ⟨local_image_le (sources N a) (canonical B).left C.left hl,
    local_image_le (N a).toFinset (canonical B).right C.right hr⟩

theorem mixed_issues (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hv : C.Valid (augment N D)) :
    issues (plan N) N ≤ issues (C.plan (augment N D)) N := by
  unfold issues
  refine sum_le_sum fun a _ => ?_
  obtain ⟨hl,hr⟩ := mixed_counts hu hn hv a
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hr)
    (Nat.mul_le_mul_left _ hr)) (Nat.mul_le_mul_left _ hl)

theorem cap_of_valid (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hv : C.Valid (augment N D)) (hc : Cap (C.plan (augment N D)) N d) :
    Cap (plan N) N d := by
  intro a
  obtain ⟨hl,hr⟩ := mixed_counts hu hn hv a
  exact ⟨hl.trans (hc a).1,hr.trans (hc a).2⟩

theorem mixed_cap (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hc : Cap (MomentRediscover.panel N) N d) : Cap (plan N) N d :=
  cap_of_valid (C := canonical N) (D := fun _ => false) hu hn (canonical_valid N) hc

end DyadicRank.MomentTicket
