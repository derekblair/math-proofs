module

public import K4D9B.Lab

/-!
K4D9B.Step — attachment steps n → n+1 at the graph level (B3 item 6(b)/(d) glue; native, Neon review pending).
`AttGood n P Nb bank`: some certificate `c` passes `attOK n P Nb c`, and if it is an `.iso t p` then `t ∈ bank`.
`att_graph`: a labelled copy of `child n P Nb` inside a strong clique of a C₈-free, Δ ≤ 9, 7-sparse graph is a labelled
copy of some `T ∈ bank` (the `.c8`/`.deg`/`.d7` certificates are contradictory by `Lab.c8`/`Lab.deg`/`Lab.d7`).
`subs n`: the sorted sublists of `0..n-1` of length ≤ 3; `ecnt n T`: the number of `T`-edges on `0..n-1`.
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

def AttGood (n P : Nat) (Nb : List Nat) (bank : List Nat) : Prop :=
  ∃ c, attOK n P Nb c = true ∧ ∀ t p, c = .iso t p → t ∈ bank

theorem good_of {n P : Nat} {Nb : List Nat} {bank : List Nat} {c : AC} (h : attOK n P Nb c = true)
    (hb : ∀ t p, c = .iso t p → t ∈ bank) : AttGood n P Nb bank := ⟨c, h, hb⟩

theorem att_graph {n P : Nat} {Nb : List Nat} {bank : List Nat} (hn : n + 1 ≤ 16) (hg : AttGood n P Nb bank)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) {Q : Finset V} {e : ℕ → V}
    (hL : Lab (n + 1) (edgeInducedGraph G C hC.1) Q e (child n P Nb)) :
    ∃ T ∈ bank, ∃ e', Lab (n + 1) (edgeInducedGraph G C hC.1) Q e' T := by
  obtain ⟨c, hc, hb⟩ := hg
  have hfree := K4D10G.Cell43.free_of G hC8
  have hle := edgeInducedGraph_le G C hC.1
  cases c with
  | c8 cl => exact absurd (hL.c8 hle hc) hfree
  | deg v =>
    simp only [attOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hL.deg hle hc.1 hc.2
    have := hdeg (e v); omega
  | d7 s =>
    simp only [attOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, h18⟩ := hc
    exact (hL.d7 hC.1 hsp hl hnd (fun x hx => by simpa using List.all_eq_true.1 hlt x hx) h18).elim
  | iso t p =>
    obtain ⟨e', he'⟩ := hL.relabel hc
    exact ⟨t, hb t p rfl, e', he'⟩

/-- sorted sublists of `0..n-1` of length ≤ 3 -/
def subs (n : Nat) : List (List Nat) :=
  [[]] ++ (List.range n).map (fun a => [a]) ++
  (List.range n).flatMap (fun a => ((List.range n).filter (a < ·)).map (fun b => [a, b])) ++
  (List.range n).flatMap (fun a => ((List.range n).filter (a < ·)).flatMap
    (fun b => ((List.range n).filter (b < ·)).map (fun c => [a, b, c])))

/-- the neighbour list of a mask -/
def nbl (n m : Nat) : List Nat := (List.range n).filter (fun i => m.testBit i)

def ecnt (n T : Nat) : Nat :=
  ((List.range n).map (fun i => ((List.range n).filter (fun j => decide (i < j) && has T i j)).length)).sum

theorem subs9_eq : subs 9 = [[], [0], [1], [2], [3], [4], [5], [6], [7], [8], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [4, 5], [4, 6], [4, 7], [4, 8], [5, 6], [5, 7], [5, 8], [6, 7], [6, 8], [7, 8], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 3, 8], [0, 4, 5], [0, 4, 6], [0, 4, 7], [0, 4, 8], [0, 5, 6], [0, 5, 7], [0, 5, 8], [0, 6, 7], [0, 6, 8], [0, 7, 8], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 3, 8], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 4, 8], [1, 5, 6], [1, 5, 7], [1, 5, 8], [1, 6, 7], [1, 6, 8], [1, 7, 8], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 3, 8], [2, 4, 5], [2, 4, 6], [2, 4, 7], [2, 4, 8], [2, 5, 6], [2, 5, 7], [2, 5, 8], [2, 6, 7], [2, 6, 8], [2, 7, 8], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 4, 8], [3, 5, 6], [3, 5, 7], [3, 5, 8], [3, 6, 7], [3, 6, 8], [3, 7, 8], [4, 5, 6], [4, 5, 7], [4, 5, 8], [4, 6, 7], [4, 6, 8], [4, 7, 8], [5, 6, 7], [5, 6, 8], [5, 7, 8], [6, 7, 8]] := by decide +kernel

theorem subs10_eq : subs 10 = [[], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8], [0, 9], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [4, 5], [4, 6], [4, 7], [4, 8], [4, 9], [5, 6], [5, 7], [5, 8], [5, 9], [6, 7], [6, 8], [6, 9], [7, 8], [7, 9], [8, 9], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 3, 8], [0, 3, 9], [0, 4, 5], [0, 4, 6], [0, 4, 7], [0, 4, 8], [0, 4, 9], [0, 5, 6], [0, 5, 7], [0, 5, 8], [0, 5, 9], [0, 6, 7], [0, 6, 8], [0, 6, 9], [0, 7, 8], [0, 7, 9], [0, 8, 9], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 2, 9], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 3, 8], [1, 3, 9], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 4, 8], [1, 4, 9], [1, 5, 6], [1, 5, 7], [1, 5, 8], [1, 5, 9], [1, 6, 7], [1, 6, 8], [1, 6, 9], [1, 7, 8], [1, 7, 9], [1, 8, 9], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 3, 8], [2, 3, 9], [2, 4, 5], [2, 4, 6], [2, 4, 7], [2, 4, 8], [2, 4, 9], [2, 5, 6], [2, 5, 7], [2, 5, 8], [2, 5, 9], [2, 6, 7], [2, 6, 8], [2, 6, 9], [2, 7, 8], [2, 7, 9], [2, 8, 9], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 4, 8], [3, 4, 9], [3, 5, 6], [3, 5, 7], [3, 5, 8], [3, 5, 9], [3, 6, 7], [3, 6, 8], [3, 6, 9], [3, 7, 8], [3, 7, 9], [3, 8, 9], [4, 5, 6], [4, 5, 7], [4, 5, 8], [4, 5, 9], [4, 6, 7], [4, 6, 8], [4, 6, 9], [4, 7, 8], [4, 7, 9], [4, 8, 9], [5, 6, 7], [5, 6, 8], [5, 6, 9], [5, 7, 8], [5, 7, 9], [5, 8, 9], [6, 7, 8], [6, 7, 9], [6, 8, 9], [7, 8, 9]] := by decide +kernel

end K4D9B.St
end
