import MathProofs.DyadicRank.MomentPinBump

/-! Before adding one row there are strictly fewer than n old
sources, so even a sink adjacent to every old source fits. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned.Discovery
variable {n : ℕ}

def buildPins (b : Route.Panel n) : List (Fin n) → (Fin n → ℕ) × ℕ
  | [] => (fun _ => 0,0)
  | x::xs =>
    let t := buildPins b xs
    let u := bumpPins t.1 (Sieve.Pinned.Discovery.keys b x)
    (u.1,t.2+u.2)

theorem buildPins_spec (N : Input n) {xs : List (Fin n)} (hx : xs.Nodup) :
    let t := buildPins (Sieve.Pinned.Discovery.prepare N).1 xs
    (∀ y, t.1 y = (xs.toFinset.filter fun i => y ∈ N i).card) ∧
    t.2 = (∑ i ∈ xs.toFinset, (N i).toFinset.card)*pinArcFee n := by
  induction xs with
  | nil => simp [buildPins]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    have hne : x ∉ xs.toFinset := fun h => hn (List.mem_toFinset.mp h)
    obtain ⟨he,hf⟩ := ih ht
    have hlt : xs.toFinset.card < n := by
      have h := card_le_univ (insert x xs.toFinset)
      rw [card_insert_of_notMem hne,Fintype.card_fin] at h
      exact h
    have ha (y : Fin n) : (buildPins (Sieve.Pinned.Discovery.prepare N).1 xs).1 y < n := by
      rw [he]
      exact (card_filter_le _ _).trans_lt hlt
    obtain ⟨hb,hc⟩ := bumpPins_spec _ ha (keys_spec N x).1
    constructor
    · intro y
      simp only [buildPins,hb,he,mem_keys,List.toFinset_cons,card_filter,sum_insert hne]
      exact Nat.add_comm _ _
    · simp only [buildPins,hf,hc,keys_length,List.toFinset_cons,sum_insert hne]
      ring

end DyadicRank.Cache.Slots.Deferred.Direct
