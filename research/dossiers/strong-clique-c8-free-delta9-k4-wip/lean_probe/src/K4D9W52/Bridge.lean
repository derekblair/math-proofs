module

public import K4D9U5.Sound
public import K4D9V.Graph
public import K4D9W61.Bridge

/-!
K4D9W52.Bridge — cell (5,2) at Δ = 9: from the KGen cell setting (`u : Fin 5 → V`) to `K4D9U5.Hyp` (port of the U-specific
part of `K4D9W61.Bridge` to |U| = 5; native, Neon review pending). `hyp_of5`: the `Hyp` of a genU(5) job (F, m) from the bit
facts `bInd G u i j = bitF5 F i j`, the labelled exterior (`einj`, `eU`, `cQ`) and `m ≤ n`.
-/

@[expose] public section
namespace K4D9W52
open SimpleGraph KGen K4D9C5 K4D10M

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- the non-edge bit of a job's `F` (K4D9C5 copy of `K4D9W61.bitF`) -/
def bitF5 (F : List (Nat × Nat)) (i j : Nat) : Nat := if isF F i j then 1 else 0

theorem isF5_comm (F : List (Nat × Nat)) (x y : Nat) : isF F x y = isF F y x := by
  unfold isF; congr 1; funext e; exact Bool.or_comm _ _

theorem bitF5_comm (F : List (Nat × Nat)) (x y : Nat) : bitF5 F x y = bitF5 F y x := by
  unfold bitF5; rw [isF5_comm]

/-- the 10 pair facts give all ordered pairs -/
theorem bits_all5 (b : Fin 5 → Fin 5 → ℕ) (hs : ∀ i j, b i j = b j i) (F : List (Nat × Nat))
    (h01 : b 0 1 = bitF5 F 0 1) (h02 : b 0 2 = bitF5 F 0 2) (h03 : b 0 3 = bitF5 F 0 3) (h04 : b 0 4 = bitF5 F 0 4) (h12 : b 1 2 = bitF5 F 1 2) (h13 : b 1 3 = bitF5 F 1 3) (h14 : b 1 4 = bitF5 F 1 4) (h23 : b 2 3 = bitF5 F 2 3) (h24 : b 2 4 = bitF5 F 2 4) (h34 : b 3 4 = bitF5 F 3 4) :
    ∀ i j : Fin 5, i ≠ j → b i j = bitF5 F i.1 j.1 := by
  have key : ∀ i j : Fin 5, i < j → b i j = bitF5 F i.1 j.1 := by
    intro i j h
    have e5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases e5 i with rfl | rfl | rfl | rfl | rfl <;> rcases e5 j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h (by decide) | simpa using h01 | simpa using h02 | simpa using h03 | simpa using h04 | simpa using h12 | simpa using h13 | simpa using h14 | simpa using h23 | simpa using h24 | simpa using h34
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [hs, key j i h, bitF5_comm]

/-- `Fin 5` labelling as a `Nat`-indexed one -/
def uu5 (u : Fin 5 → V) : Nat → V := fun x => if h : x < 5 then u ⟨x, h⟩ else u 0

theorem uu5_lt (u : Fin 5 → V) (x : Nat) (hx : x < 5) : uu5 u x = u ⟨x, hx⟩ := by simp [uu5, hx]

theorem uset5 (u : Fin 5 → V) (U : Finset V) (hUimg : Finset.univ.image u = U) : K4D9U5.Uset (uu5 u) = U := by
  ext v; unfold K4D9U5.Uset; rw [Finset.mem_image, ← hUimg, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := Finset.mem_range.1 hx
    exact ⟨⟨x, hx'⟩, Finset.mem_univ _, (uu5_lt u x hx').symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i.1, Finset.mem_range.2 i.2, uu5_lt u i.1 i.2⟩

theorem gU_of5 (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V) (F : List (Nat × Nat))
    (hbits : ∀ i j : Fin 5, i ≠ j → K4D9V.bInd G u i j = bitF5 F i.1 j.1) :
    ∀ x < 5, ∀ y < 5, x ≠ y → (G.Adj (uu5 u x) (uu5 u y) ↔ isF F x y = false) := by
  intro x hx y hy hxy
  have h := hbits ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Fin.val e))
  rw [uu5_lt u x hx, uu5_lt u y hy]
  unfold K4D9V.bInd bitF5 at h
  by_cases ha : G.Adj (u ⟨x, hx⟩) (u ⟨y, hy⟩) <;> cases hf : isF F x y <;> simp_all

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

theorem nb_eq5 [DecidableRel (edgeInducedGraph G C hC).Adj] (u : Fin 5 → V) (hUimg : Finset.univ.image u = U)
    (x : Nat) (hx : x < 5) :
    (((edgeInducedGraph G C hC).neighborFinset (uu5 u x)) \ K4D9U5.Uset (uu5 u)) = extNbrs C U (u ⟨x, hx⟩) := by
  rw [uset5 u U hUimg, uu5_lt u x hx]
  ext w
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, extNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end

/-- the `Hyp` of a genU(5) job -/
theorem hyp_of5 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 5 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V) (q : Nat) (cq : List (Nat × Nat))
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) (eU : ∀ a < q, e a ∉ U)
    (cQ : ∀ a < q, ∀ b < q, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ cq a b = true))
    (cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q) (F : List (Nat × Nat)) (m : List Nat)
    (hbits : ∀ i j : Fin 5, i ≠ j → K4D9V.bInd G u i j = bitF5 F i.1 j.1)
    (hFd : ∀ v < 5, dF F v = ((List.range 5).filter fun w => w != v && isF F v w).length)
    (hm : ∀ x (hx : x < 5), m.getD x 0 ≤ (extNbrs C U (u ⟨x, hx⟩)).card) :
    K4D9U5.Hyp G (edgeInducedGraph G C hC.1) (uu5 u) e q cq F m := by
  refine ⟨K4D9P.Cell43.sc_of G C hC, K4D9P.Cell43.free_of G hC8, hdeg, ?_, einj, ?_, gU_of5 G u F hbits, cQ, cqlt, hFd, ?_⟩
  · intro x hx y hy h
    rw [uu5_lt u x hx, uu5_lt u y hy] at h
    exact congrArg Fin.val (hu_inj h)
  · intro x hx a ha h
    rw [uu5_lt u x hx] at h
    exact eU a ha (h ▸ hu_mem _)
  · intro x hx
    rw [nb_eq5 G C hC.1 U u hUimg x hx]
    exact hm x hx

end K4D9W52
end
