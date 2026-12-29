import MathProofs.DyadicRank.StoredChainGuardCache
import MathProofs.DyadicRank.MomentTwinGate

/-! Scan only the current row, even if the selected neighbor
has much larger outdegree. A length check supplies the reverse
inclusion. The extra carry is retained even on rejecting inputs. -/
namespace DyadicRank.StoredChain
open Finset Batch
open Route (Input Panel row member)
open Sieve.Pinned.Discovery (keys prepare mem_keys)
variable {n : ℕ} {N : Input n} {x a : Fin n}

def matchesRow (b : Panel n) (d : Fin n → ℕ) (x a : Fin n) :=
  let u := Bits.adc (bits n) (d a) 0 1
  let r := row b a
  decide (d x = u.1) && (keys b x).all (fun y => decide (y = a) || member r y)

theorem matches_iff (ha : a ∉ N a) :
    matchesRow (prepare N).1 (degree N) x a = true ↔ Peels N x a := by
  have hp (y : Fin n) : member (row (prepare N).1 a) y = true ↔ y ∈ N a :=
    MomentTwin.probe_iff N a y
  simp only [matchesRow,Bits.adc_spec (bits n) (degree N a) 0 1 (degree_fit N a) (by
    have h := lt_two_pow n
    omega) (by decide),Nat.add_zero,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,mem_keys,hp]
  constructor
  · rintro ⟨hd,hs⟩
    unfold Peels
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [mem_insert,List.mem_toFinset]
      exact hs y (List.mem_toFinset.mp hy)
    · rw [card_insert_of_notMem (show a ∉ (N a).toFinset from fun e =>
        ha (List.mem_toFinset.mp e))]
      exact hd.ge
  · intro h
    exact ⟨h.degree_eq ha,fun y hy => (h.mem y).mp hy⟩

def inspectRow (b : Panel n) (d : Fin n → ℕ) (x : Fin n) :=
  match keys b x with
  | [] => true
  | y::ys => matchesRow b d x (champion d y ys)

theorem inspect_sound (hn : ∀ a, a ∉ N a)
    (h : inspectRow (prepare N).1 (degree N) x = true) (hx : ∃ y, y ∈ N x) :
    ∃ a, Peels N x a := by
  unfold inspectRow at h
  cases he : keys (prepare N).1 x with
  | nil =>
    obtain ⟨y,hy⟩ := hx
    have hm := (mem_keys N x y).mpr hy
    simp [he] at hm
  | cons y ys =>
    rw [he] at h
    exact ⟨champion (degree N) y ys,(matches_iff (hn _)).mp h⟩

theorem inspect_complete (h : Law N) (x : Fin n) :
    inspectRow (prepare N).1 (degree N) x = true := by
  unfold inspectRow
  cases he : keys (prepare N).1 x with
  | nil => rfl
  | cons y ys =>
    have hm (z : Fin n) : z ∈ y::ys ↔ z ∈ N x := by rw [← he,mem_keys]
    obtain ⟨ha,hmax⟩ := champion_spec N y ys
    exact (matches_iff (h.1 _)).mpr (peel_max h ((hm _).mp ha)
      (fun z hz => hmax z ((hm _).mpr hz)))

def test (N : Input n) : Bool :=
  let b := (prepare N).1
  let xs := List.finRange n
  let t := census b xs
  xs.all fun x => decide (member (row b x) x ≠ true) &&
    inspectRow b (lookupDegree t) x

theorem test_iff (N : Input n) : test N = true ↔ Law N := by
  have hp (x : Fin n) : member (row (prepare N).1 x) x = true ↔ x ∈ N x :=
    MomentTwin.probe_iff N x x
  simp only [test,census_eq,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.and_eq_true,decide_eq_true_eq,ne_eq,hp]
  constructor
  · intro h
    have hn : ∀ x, x ∉ N x := fun x => (h x).1
    exact law_of_peels hn (fun x => inspect_sound hn (h x).2)
  · exact fun h x => ⟨h.1 x,inspect_complete h x⟩

end DyadicRank.StoredChain
