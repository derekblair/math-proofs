import URMRun
import URMProject
import URMDouble

namespace URMForestLift.Reduction
variable {E V W : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [LinearOrder W]
    (p : E → V × V) (w : E → W) (a : E → Prop) [DecidablePred a] [Fintype (Subtype a)]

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
  · exact iff_of_false Bool.false_ne_true (by assumption)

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

namespace URMForestLift.Reduction

/-- Intermediate runs are proof witnesses only. They can use arbitrary ties. -/
theorem finite_run {I V W : Type} [Finite I] [Fintype V] [LinearOrder W]
    (p : I → V × V) (w : I → W) (a : I → Prop) : ∃ s, On p w a s := by
  classical
  letI := Fintype.ofFinite (Subtype a)
  exact ⟨_,masked_on p w a Finset.univ.toList (by intro i; simp)⟩

namespace Piece
variable {E F V W R : Type} [LinearOrder W]
    [LinearOrder E] [LinearOrder F] [LinearOrder V]
    [Finite E] [Finite F] [Fintype V]
    {g r : Tree E V} {h z : Tree F V} {b : Finset V} {w : E → W} {v : F → W}
    {l : List (V × Option E)} {n : List (V × Option F)}

theorem finiteDoubleSafe (tr : Trace w b g l r) (ts : Trace v b h n z)
    {a : Set E} {c : Set F}
    (out : Exterior g b (fun j : c => h.ends j.val))
    (other : Exterior h b (fun i : ↥r.edges => r.ends i.val))
    (left : On g.ends w a (fun e => e ∈ g.edges))
    (right : On h.ends v c (fun e => e ∈ h.edges))
    (sel : W → Prop) (rank : V → R)
    (ok : ∀ i ∈ a, sel (w i) → i ∈ g.edges)
    (good : ∀ i ∈ c, sel (v i) → i ∈ h.edges)
    {u : E ⊕ c → Prop} {s : F ⊕ ↥r.edges → Prop}
    (full : On (Sum.elim g.ends (fun j : c => h.ends j.val))
      (Sum.elim w (fun j => v j.val)) (inputs a) u)
    (small : On (Sum.elim z.ends (fun i : ↥r.edges => r.ends i.val))
      (Sum.elim v (fun i => w i.val)) (active z) s) :
    Safe (glued g (fun j : c => h.ends j.val) w (fun j => v j.val) sel rank) (inputs a) u ↔
    Safe (glued z (fun i : ↥r.edges => r.ends i.val) v (fun i => w i.val) sel rank) (active z) s := by
  obtain ⟨k,first⟩ := finite_run (Sum.elim r.ends (fun j : c => h.ends j.val))
    (Sum.elim w (fun j => v j.val)) (active r)
  obtain ⟨t,second⟩ := finite_run (Sum.elim h.ends (fun i : ↥r.edges => r.ends i.val))
    (Sum.elim v (fun i => w i.val)) (inputs c)
  exact doubleSafe tr ts out other left right sel rank ok good full first second small

end Piece
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.finite_run
#print axioms URMForestLift.Reduction.Piece.finiteDoubleSafe
