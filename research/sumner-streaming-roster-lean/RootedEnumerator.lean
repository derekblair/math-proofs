import RootNormalize
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

namespace SumnerSignedRoster

theorem fixed_cons (s : Bool) (c d : Forest) :
    normalize (.cons s c d) = .cons s c d ↔
    normalize c = c ∧ normalize d = d ∧ (branches (.cons s c d)).Pairwise childLE := by
  constructor
  · intro h
    have hs := normalize_branches_sorted (.cons s c d)
    rw [h] at hs
    have hc := (normalize_fixed_and_children_fixed (.cons s c d)).2
    rw [h] at hc
    have e : normalize c = c := hc (s,c) (by simp [branches])
    refine ⟨e,normalize_fixed_of_sorted d ?_ (fun x hx => hc x (by simp [branches,hx])),hs⟩
    exact (List.pairwise_cons.mp hs).2
  · rintro ⟨hc,hd,hs⟩
    apply normalize_fixed_of_sorted _ hs
    have hk := (normalize_fixed_and_children_fixed d).2
    rw [hd] at hk
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hc
    · exact hk x h

/-- Each iteration allocates the exact remaining link budget between the
first child and the remaining siblings, and checks the literal sorted order.
The finite-set representation removes duplicates without a hash assumption. -/
def generate : Nat → Nat → Finset Forest
  | 0, _ => ∅
  | _+1, 0 => {.nil}
  | k+1, n+1 =>
      ((Finset.range (n+1)).biUnion (fun i =>
        ((Finset.univ : Finset Bool) ×ˢ (generate k i ×ˢ generate k (n-i))).image
          (fun t => Forest.cons t.1 t.2.1 t.2.2))).filter
        (fun t => (branches t).Pairwise childLE)

theorem mem_generate_succ (f n : Nat) (t : Forest) :
    t ∈ generate (f+1) (n+1) ↔
      ∃ i ≤ n, ∃ s c d, c ∈ generate f i ∧ d ∈ generate f (n-i) ∧
          t = .cons s c d ∧ (branches t).Pairwise childLE := by
  rw [generate, Finset.mem_filter]
  constructor
  · rintro ⟨hq,hord⟩
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨⟨s,c,d⟩,hs,hm⟩ := Finset.mem_image.mp hp
    obtain ⟨_,hparts⟩ := Finset.mem_product.mp hs
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hparts
    exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),s,c,d,hc,hd,hm.symm,hord⟩
  · rintro ⟨i,hi,s,c,d,hc,hd,rfl,hord⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩,hord⟩
    exact Finset.mem_image.mpr ⟨(s,c,d),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hc,hd⟩⟩,rfl⟩

theorem links_zero_iff (t : Forest) : links t = 0 ↔ t = .nil := by
  cases t <;> simp [links]

/-- The generator is both sound and complete for the exact budget whenever
the recursion fuel exceeds that budget. Completeness quantifies over all
syntax, not only keys observed in an external roster. -/
theorem correct_generate (fuel budget : Nat) (h : budget < fuel) (t : Forest) :
    t ∈ generate fuel budget ↔ links t = budget ∧ normalize t = t := by
  induction fuel generalizing t budget with
  | zero => omega
  | succ f ih =>
    cases budget with
    | zero =>
      rw [generate, Finset.mem_singleton, links_zero_iff]
      exact ⟨fun e => ⟨e,by rw [e]; rfl⟩,And.left⟩
    | succ n =>
      rw [mem_generate_succ]
      constructor
      · rintro ⟨i,hi,s,c,d,hc,hd,rfl,hs⟩
        have hb : n < f := by omega
        obtain ⟨ec,nc⟩ := (ih i (by omega : i < f) c).mp hc
        obtain ⟨ed,nd⟩ := (ih (n-i) (by omega : n-i < f) d).mp hd
        exact ⟨by simp only [links,ec,ed]; omega, (fixed_cons s c d).mpr ⟨nc,nd,hs⟩⟩
      · intro ⟨ht,hn⟩
        cases t with
        | nil => simp [links] at ht
        | cons s c d =>
          have eq : links c + links d = n := by simp [links] at ht; omega
          have e : n - links c = links d := by omega
          have hb : n < f := by omega
          obtain ⟨hc,hd,hs⟩ := (fixed_cons s c d).mp hn
          refine ⟨links c,by omega,s,c,d,?_ , ?_ , rfl, hs⟩
          · exact (ih _ (by omega : links c < f) c).mpr ⟨rfl,hc⟩
          · exact (ih _ (by omega : n-links c < f) d).mpr ⟨e.symm,hd⟩

/-- One copy per literal canonical rooted signed tree of exactly n vertices. -/
def rootedRoster (n : Nat) : Finset Forest :=
  if n = 0 then ∅ else generate n (n-1)

theorem rootedRoster_exact (n : Nat) (t : Forest) :
    t ∈ rootedRoster n ↔ order t = n ∧ normalize t = t := by
  unfold rootedRoster
  split
  · next h => simp [h, order]
  · next h =>
    rw [correct_generate n (n-1) (by omega) t]
    unfold order
    exact and_congr_left fun _ => by omega

def rootedKeyRoster (n : Nat) : Finset Nat := (rootedRoster n).image (fun t => pack (word t))

theorem rootedKeyRoster_card (n : Nat) : (rootedKeyRoster n).card = (rootedRoster n).card := by
  exact Finset.card_image_of_injective _ packed_word_injective

-- Kernel-only small controls for the exact recurrence.
example : (rootedRoster 0).card = 0 := by decide
example : (rootedRoster 1).card = 1 := by decide
example : (rootedRoster 2).card = 2 := by decide
example : (rootedRoster 3).card = 7 := by decide
example : (rootedRoster 4).card = 26 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
example : (rootedRoster 5).card = 107 := by decide

#print axioms fixed_cons
#print axioms correct_generate
#print axioms rootedRoster_exact
#print axioms rootedKeyRoster_card
end SumnerSignedRoster
