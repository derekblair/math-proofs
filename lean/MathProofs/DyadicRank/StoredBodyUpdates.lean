import MathProofs.DyadicRank.StoredBodyVolume
import MathProofs.DyadicRank.StoredLiftController

/-! The output list contains exactly one update per original site
in volume for each word. Every update lies in the old rectangle.
No assumption about distinct destinations is needed for accumulation. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
variable {p n q : ℕ}

def inside (p n : ℕ) (s : Site) := s.1 < p+2 ∧ s.2 < n
def bounded (p n : ℕ) (xs : Updates q) := ∀ t ∈ xs, inside p n t.1

theorem factors_fit {u : List ℕ} (hu : u.length = p) (k : ℕ) :
    ∀ s ∈ StoredLift.factors n u k, inside p n s := by
  intro s hs
  simp only [StoredLift.factors] at hs
  split at hs
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ⟨member_bound hu hi,by assumption⟩
  · contradiction

theorem scatter_fit (v : Weight q) (g : ZMod q) (xs : List Site)
    (h : ∀ s ∈ xs, inside p n s) : bounded p n (scatter v xs g) := by
  induction xs generalizing g with
  | nil => exact fun _ ht => (List.not_mem_nil ht).elim
  | cons s xs ih =>
    intro t ht
    rw [scatter,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact h s List.mem_cons_self
    · exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi)) t ht

theorem distribute_fit {u : List ℕ} (hu : u.length = p) (v : Weight q)
    (js : List ℕ) (gs : List (ZMod q)) : bounded p n (distribute n u v js gs) := by
  induction js generalizing gs with
  | nil => exact fun _ ht => (List.not_mem_nil ht).elim
  | cons j js ih =>
    cases gs with
    | nil => exact fun _ ht => (List.not_mem_nil ht).elim
    | cons g gs =>
      intro t ht
      rw [distribute,List.mem_append] at ht
      exact ht.elim (scatter_fit v g _ (factors_fit hu _) t) (ih gs t)

theorem combined (c : Plan q) (v : Weight q) (us : List (List ℕ))
    (h : ∀ u ∈ us, u ∈ partitions c.p) :
    let y := (combine c v us (us.map (answer c v))).2
    bounded c.p c.n y ∧ y.length = us.length*((c.p+2)*c.n) := by
  induction us with
  | nil => exact ⟨fun _ ht => (List.not_mem_nil ht).elim,by simp [combine]⟩
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    obtain ⟨hb,hl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,combine]
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with hm|hm
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
        exact distribute_fit ((mem_partitions _ _).mp hu).1 v _ _ a ha
      · exact hb t hm
    · rw [List.length_append,scale,List.length_map,hl,List.length_cons,Nat.succ_mul us.length,
        Nat.add_comm]
      exact congrArg (us.length*((c.p+2)*c.n) + ·) (word_length (n := c.n) u hu v _)

end DyadicRank.StoredBody
