import MathProofs.DyadicRank.StoredBuildStrip

/-! Build each weighted projection in vertex order. Its input support
is the appropriate incident set intersected with the middle shore.
The two directions use the same per-vertex price. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula Tape.Ram
open StoredCut (outSet inSet price price_base)
open Route (Input)
variable {n h b : ℕ} {I : Type}

def BoundedRow (h : ℕ) (z : Row n I) :=
  ∀ x, SimpleFormula (z x) ∧ (z x).size ≤ h

def project (s : Finset (Fin n)) (z u : Row n I) : Formula I :=
  collect (fun i => node true (u i) (z i)) (s.sort (· ≤ ·))

def sendOut (N : Input n) (s : Finset (Fin n)) (z : Row n I) (w : Col n I) : Col n I :=
  w.map fun a => (fun x => project (outSet N x ∩ s) z a.1,a.2)

def sendIn (N : Input n) (t : Finset (Fin n)) (z : Row n I) (w : Col n I) : Col n I :=
  w.map fun a => (a.1,fun y => project (inSet N y ∩ t) z a.2)

theorem project_order (s : Finset (Fin n)) (z u : Row n I) :
    Reorders (project s z u) (gather s (fun i => node true (u i) (z i))) := by
  unfold project
  refine reorders_gather _ s (sort_nodup s (· ≤ ·)) ?_
    (fun i => node true (u i) (z i)) _ (fun _ => Reorders.refl _)
  ext i
  rw [List.mem_toFinset,mem_sort]

theorem project_spec (N : Input n) (x : Fin n) (s : Finset (Fin n)) {z u : Row n I}
    (hz : BoundedRow h z) (hu : BoundedRow b u)
    (hs : s.card ≤ (outSet N x).card+(inSet N x).card) :
    SimpleFormula (project s z u) ∧ (project s z u).size ≤ price N b h x := by
  have ho := project_order s z u
  let f := fun i => node true (u i) (z i)
  refine ⟨ho.literals (simple_gather s f (fun i => ⟨(hu i).1,(hz i).1⟩)),?_⟩
  rw [ho.length]
  refine (size_gather_le s f (b+h+1)
    (fun i => Nat.succ_le_succ (Nat.add_le_add (hu i).2 (hz i).2))).trans ?_
  rw [price,Nat.add_assoc 1 (outSet N x).card (inSet N x).card,add_mul,one_mul]
  exact Nat.add_le_add (by unfold StoredCut.unit; omega)
    (Nat.mul_le_mul hs (by unfold StoredCut.unit; omega))

theorem sent (N : Input n) (s t : Finset (Fin n)) {z : Row n I} {w : Col n I}
    (hz : BoundedRow h z) (hw : Fits (fun _ => b) w) :
    Fits (price N b h) (sendOut N s z w) ∧ Fits (price N b h) (sendIn N t z w) := by
  constructor
  · intro a ha x
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hr := (hw u hu x).2
    exact ⟨project_spec N x (outSet N x ∩ s) (u := u.1) (b := b) hz (fun i => (hw u hu i).1)
      ((card_le_card inter_subset_left).trans (Nat.le_add_right _ _)),
      hr.1,hr.2.trans (price_base N b h x)⟩
  · intro a ha x
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hl := (hw u hu x).1
    exact ⟨⟨hl.1,hl.2.trans (price_base N b h x)⟩,
      project_spec N x (inSet N x ∩ t) (u := u.2) (b := b) hz (fun i => (hw u hu i).2)
        ((card_le_card inter_subset_left).trans (Nat.le_add_left _ _))⟩

end DyadicRank.StoredBuild
