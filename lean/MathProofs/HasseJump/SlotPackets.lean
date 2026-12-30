import MathProofs.HasseJump.ExtremaPacketCost
import MathProofs.HasseJump.SlotTables

/-! # One compiled histogram for each pair of leaf multiplicities

The third coordinate of the interpolation grid only changes the evaluation
point. It reuses the same list of binary coefficients.
-/
namespace HasseJump.Clique.Slots.Packets
open HasseTreedepth Param Finset
open Binary (Word)
open Extrema.Program (Packet bins prepare bins_eq prepare_card bin_ranked pts_bins)

abbrev Matrix := List (List Packet)
abbrev Data := List (List (List Word))

def run (xs : Matrix) : Data := xs.map (List.map bins)

theorem pts_run {M : CostModel} : PTS M run := by
  have row : PTS M fun xs : List Packet => xs.map bins :=
    PTS.map₂ (F := fun _ => bins) PTS.ident (PTS.snd.comp pts_bins)
  exact PTS.map₂ (F := fun _ => List.map bins) PTS.ident (PTS.snd.comp row)

def polynomial (ws : List Word) (z : ℚ) :=
  ∑ j ∈ range ws.length, (Binary.value (ws.getD j []) : ℚ) * z^j

def read (xs : Data) : Samples :=
  fun a b i => polynomial ((xs.getD a []).getD b []) (point i)

open scoped Classical
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {C : V → V → Bool} {t : Term V K}

theorem polynomial_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (z : ℚ) :
    polynomial (bins (prepare t)) z = evaluate t z := by
  rw [polynomial,evaluate,bins_eq,List.length_map,List.length_range,prepare_card]
  apply sum_congr rfl
  intro j hj
  have hj' : j < Fintype.card V+1 := mem_range.mp hj
  rw [getD_of_lt [] (by simpa only [List.length_map,List.length_range] using hj'),
    List.getElem_map,List.getElem_range,bin_ranked h d hd,Extrema.histogram_ranked h d hd,
    Int.cast_natCast]

def cell (t : Term V K) (p : Request V) (a b : ℕ) : Packet :=
  prepare (probe (copyOwner (marks p false) (marks p true) a b) t)

def grid (t : Term V K) (p : Request V) : Matrix :=
  (List.range ((marks p false).card+1)).map fun a =>
    (List.range ((marks p true).card+1)).map (cell t p a)

private theorem get_range {A : Type} (f : ℕ → A) (d : A) {j n : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [getD_of_lt d (by simpa only [List.length_map,List.length_range] using hj),
    List.getElem_map,List.getElem_range]

theorem read_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (p : Request V)
    {a b : ℕ} (ha : a < (marks p false).card+1) (hb : b < (marks p true).card+1) (i : ℕ) :
    read (run (grid t p)) a b i = observations t p a b i := by
  let owner := copyOwner (marks p false) (marks p true) a b
  obtain ⟨pres,f,hf⟩ := probe_ranked owner h d hd
  simp only [read,run,grid,List.map_map,Function.comp_def]
  rw [get_range _ [] ha,get_range _ [] hb]
  exact polynomial_eq pres f hf (point i)

def queryGrid (t : Term V K) (j : ℕ) (p : Request V) : ℕ :=
  if Disjoint (marks p false) (marks p true) then
    (extract (Fintype.card V) (marks p false).card (marks p true).card j
      (read (run (grid t p)))).num.toNat
  else 0

theorem queryGrid_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (j : ℕ) (p : Request V) :
    queryGrid t j p = (PrefixRank.fiber bit (atSize C j) p).card := by
  have eq : extract (Fintype.card V) (marks p false).card (marks p true).card j
      (read (run (grid t p))) =
      extract (Fintype.card V) (marks p false).card (marks p true).card j (observations t p) := by
    unfold extract Grid.applyGrid
    apply sum_congr rfl
    intro i _
    apply congrArg (Grid.weights point (Fintype.card V) (pick j) i * ·)
    apply sum_congr rfl
    intro a ha
    apply congrArg (Grid.weights (copies i) (marks p false).card (pick (marks p false).card) a * ·)
    apply sum_congr rfl
    intro b hb
    exact congrArg (Grid.weights (copies i) (marks p true).card (pick 0) b * ·)
      (read_eq h d hd p (mem_range.mp ha) (mem_range.mp hb) i)
  rw [← query_eq h d hd j p,queryGrid,eq,query]

end
end HasseJump.Clique.Slots.Packets
