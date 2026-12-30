import MathProofs.HasseJump.SignedCompression

/-! # Two numerical translations for signed winner matrices

Read the retained square at its actual addresses in the full square.
For the inverse direction use existential tests, so missing coordinates
are false even for an empty retained list.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram SignedDecisions
open Binary (Word decisions indices pairs)
open Biclique (square)
open Targets (Source)

def readCell (n : ℕ) (z : Word) (i j : ℕ) := z.getD (i*n+j) false

def shrink (n : ℕ) (l : List ℕ) (z : Word) :=
  (decisions l.length).map fun e => readCell n z (l.getD e.1 0) (l.getD e.2 0)

def restoreCell (l : List ℕ) (z : Word) (e : ℕ × ℕ) :=
  (decisions l.length).any fun ij =>
    (decide (l.getD ij.1 0 = e.1) && decide (l.getD ij.2 0 = e.2)) &&
      readCell l.length z ij.1 ij.2

def expand (n : ℕ) (l : List ℕ) (z : Word) :=
  (decisions n).map (restoreCell l z)

theorem addresses (n : ℕ) : decisions n = (pairs n).map indices := by
  rw [Binary.decisions,← Targets.numbered n]
  exact Frontier.Transport.pairs (Targets.number n) _

theorem cell_eq {n : ℕ} (S : Selection (Fin n)) (i j : Fin n) :
    readCell n (square S) i.val j.val = S i j := by
  simpa [readCell,square,pairs,bit] using! Binary.product_cell (List.finRange n)
    (List.finRange n) (fun e => S e.1 e.2) i.val j.val (by simp) (by simp)

variable (x : Source) (S : Selection (Fin x.1.code.N))

theorem shrink_eq :
    shrink x.1.code.N (retained x) (square S) = square (readback (name x) S) := by
  rw [shrink,addresses,List.map_map]
  exact List.map_congr_left fun e _ => cell_eq S (name x e.1) (name x e.2)

theorem restore_eq (h : S ∈ opt x) (a b : Fin x.1.code.N) :
    restoreCell (retained x) (square (readback (name x) S)) (a.val,b.val) = S a b := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have legal := winner_legal (w := wt x) (R := x.1.code.rel) h
  apply Bool.eq_iff_iff.mpr
  rw [restoreCell,addresses,List.any_map,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,j⟩,_,hit⟩
    obtain ⟨both,yes⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
    have ai : name x i = a := Fin.ext (of_decide_eq_true l)
    have bj : name x j = b := Fin.ext (of_decide_eq_true r)
    have present : S (name x i) (name x j) = true :=
      (cell_eq (readback (name x) S) i j).symm.trans yes
    rwa [ai,bj] at present
  · intro yes
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := supported x S legal a b yes
    refine ⟨(i,j),List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true rfl⟩,?_⟩⟩
    exact (cell_eq (readback (name x) S) i j).trans yes

theorem expand_eq (h : S ∈ opt x) :
    expand x.1.code.N (retained x) (square (readback (name x) S)) = square S := by
  rw [expand,addresses,List.map_map]
  exact List.map_congr_left fun e _ => restore_eq x S h e.1 e.2

end HasseJump.Clique.Active
