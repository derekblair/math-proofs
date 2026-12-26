import URMRun
import URMProject
import URMDouble

namespace URMForestLift.Reduction
variable {E V W : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [LinearOrder W]
    (p : E → V × V) (w : E → W) (a : E → Prop) [DecidablePred a]

/-- Run on the live occurrence names only, then extend by false. -/
def masked (l : List (Subtype a)) (i : E) : Bool :=
  if hi : a i then forest (fun j : Subtype a => p j.val) (fun j => w j.val) l ⟨i,hi⟩
  else false

theorem masked_on (l : List (Subtype a)) (all : ∀ i, i ∈ l) :
    On p w a (fun i => masked p w a l i = true) := by
  have sub : ∀ i, masked p w a l i = true → a i := by
    intro i h
    by_contra no
    simp [masked,no] at h
  rw [on_iff sub]
  have eq : (fun j : Subtype a => masked p w a l j.val = true) =
      (fun j : Subtype a =>
        forest (fun k : Subtype a => p k.val) (fun k => w k.val) l j = true) := by
    funext j
    simp only [masked, dif_pos j.property]
  rw [eq]
  exact forest_greedy _ _ l all

end URMForestLift.Reduction

namespace URMForestLift.Reduction
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    [Fintype E] [Fintype V] (p : E → V × V) (w : E → W)
    (a : E → Prop) [DecidablePred a]

/-- Order by occurrence ID before the stable descending score sort. -/
def accepted : Finset E :=
  Finset.univ.filter fun i =>
    masked p w a (Finset.univ.sort (· ≤ ·)) i = true

theorem accepted_on : On p w a (fun i => i ∈ accepted p w a) := by
  simpa only [accepted, Finset.mem_filter, Finset.mem_univ, true_and] using
    masked_on p w a (Finset.univ.sort (· ≤ ·)) (by intro i; simp)

variable (X b : Finset V) (hb : b ⊆ X)
    (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X)

def scanTree (X : Finset V) (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X) :
    Tree E V :=
  (accepted_on p w a).toTree X (accepted p w a) (fun _ => Iff.rfl) inside

/-- Test loss before compression, since compression can hide selected edges. -/
def transition (sel : W → Bool) (hb : b ⊆ X)
    (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X) :
    Option (Compression w b (scanTree p w a X inside)) :=
  if ∀ i, a i → sel (w i) = true → i ∈ accepted p w a then
    some (compress w b (scanTree p w a X inside) hb)
  else none

include hb inside in
theorem transition_ok (sel : W → Bool) {R : Type} (rank : V → R) :
    (transition p w a X b sel hb inside).isSome = true ↔
      Piece.Safe ⟨p,w,fun z => sel z = true,rank⟩ a (fun i => i ∈ accepted p w a) := by
  change _ ↔ ∀ i, a i → sel (w i) = true → i ∈ accepted p w a
  unfold transition
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

theorem compress_map {U : Type} [LinearOrder U] (f : W → U) (mono : StrictMono f)
    (g : Tree E V) (h : b ⊆ g.vertices) :
    (compress w b g h).log = (compress (f ∘ w) b g h).log ∧
    (compress w b g h).tree = (compress (f ∘ w) b g h).tree :=
  ((compress w b g h).trace.mapScores f mono).unique (compress (f ∘ w) b g h).trace

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.masked_on
#print axioms URMForestLift.Reduction.accepted_on
#print axioms URMForestLift.Reduction.transition_ok
#print axioms URMForestLift.Reduction.compress_map
