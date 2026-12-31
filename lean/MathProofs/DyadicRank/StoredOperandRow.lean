import MathProofs.DyadicRank.StoredOperandIndex
import MathProofs.DyadicRank.StoredOperandCut

/-! Each projected side receives only its vertex, role and bank
descriptors. The same routines cover the inherited incoming terms
of every descendant. The row and column orientations use different
directories, including when both emitted coefficients are zero. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Route (Input panel)
open StoredStream (clean)
open StoredPath (Heap PanelAt)
open StoredLayer (tokens)
open StoredJet (Site)
open StoredBuild (prepare)
open Sieve.Pinned (middleInputs)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n b q A H p u : ℕ} {s : Heap} {N L : Input n} {a h m : Bank}
variable {xs ys : List (Fin n)} {f : Fin n → ZMod q}

def indexed (A u b H : ℕ) (d m a h : Bank) (i : Fin p) (x : Fin n) :=
  let y := head H h x
  let z := project A u b d m a (fun j : Fin n => (⟨.inr i,j⟩ : Site n p)) y.1
  (z.1,y.2+z.2)

def unit (A H n b : ℕ) := rate A H n b + cell n H

theorem indexed_spec (hp : PanelAt A s (panel (clean N) xs ys).1 u)
    (hi : Image b xs f m) (hl : Indexed H L a h) (i : Fin p) (x : Fin n)
    (hx : (L x).length ≤ n) :
    let z := indexed A u b H s.mem m a h i x
    z.1 = tokens (StoredBuild.applyRow (StoredBuild.screen (L x) xs.toFinset)
      (middleInputs n p i) (fun j => StoredDigit.numeral b (f j).val)) ∧
      z.2 ≤ ((L x).length+1)*unit A H n b := by
  obtain ⟨hr,hc⟩ := head_spec hl x
  obtain ⟨he,ht⟩ := project_spec hp hi (fun j : Fin n => (⟨.inr i,j⟩ : Site n p)) (L x) hr hx
  refine ⟨he,?_⟩
  dsimp only [indexed]
  rw [hc,unit,Nat.mul_add]
  have hb := Nat.le_mul_of_pos_left (cell n H) (Nat.succ_pos (L x).length)
  exact (Nat.add_le_add hb ht).trans_eq (Nat.add_comm _ _)

theorem short (N : Input n) (x : Fin n) : ((MomentTwin.transpose N).1 x).length ≤ n := by
  rw [MomentTwin.transpose_eq]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem outgoing (hp : PanelAt A s (panel (clean N) xs ys).1 u)
    (hi : Image b xs f m) (hl : Indexed H (prepare N).1.rows a h) (i : Fin p) (x : Fin n) :
    let z := indexed A u b H s.mem m a h i x
    z.1 = tokens (StoredBuild.project (StoredCut.outSet N x ∩ xs.toFinset)
      (middleInputs n p i) (fun j => StoredDigit.numeral b (f j).val)) ∧
      z.2 ≤ (((prepare N).1.rows x).length+1)*unit A H n b := by
  obtain ⟨he,ht⟩ := indexed_spec hp hi hl i x (short (MomentTwin.transpose N).1 x)
  rw [StoredBuild.row_eq] at he
  exact ⟨he,ht⟩

theorem incoming (hp : PanelAt A s (panel (clean N) ys xs).1 u)
    (hi : Image b ys f m) (hl : Indexed H (prepare N).1.cols a h) (i : Fin p) (x : Fin n) :
    let z := indexed A u b H s.mem m a h i x
    z.1 = tokens (StoredBuild.project (StoredCut.inSet N x ∩ ys.toFinset)
      (middleInputs n p i) (fun j => StoredDigit.numeral b (f j).val)) ∧
      z.2 ≤ (((prepare N).1.cols x).length+1)*unit A H n b := by
  obtain ⟨he,ht⟩ := indexed_spec hp hi hl i x (short N x)
  dsimp only [prepare] at he
  rw [StoredBuild.screen_eq] at he
  exact ⟨he,ht⟩

end DyadicRank.StoredOperand
