module

public import K4D9W61.Bridge
public import K4D9S.Graph
import K4D9W61.J.E3_0
import K4D9W61.J.E3_1
import K4D9W61.J.E3_2
import K4D9W61.J.E3_3
import K4D9W61.J.E3_4
import K4D9W61.J.E3_5
import K4D9W61.J.E3_6
import K4D9W61.J.E3_7
import K4D9W61.J.E3_8
import K4D9W61.J.E3_9

/-! K4D9W61.S3_0 — genU(6) job slots j0..j9 of `K4D9T3.W61E` for cell (6,1) band E = 3, instantiated at the graph
(b := bInd G u, n := |extNbrs C U (u ·)|); split out of K4D9W61.B3 for the 1000 MiB cap (w61d9/b3split; native, Neon review pending). -/

@[expose] public section
namespace K4D9W61
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D10W K4D9C6

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem sl3_0 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 0 → K4D9X.bInd G u 0 3 = 0 → K4D9X.bInd G u 0 4 = 0 → K4D9X.bInd G u 0 5 = 0 → K4D9X.bInd G u 1 2 = 0 → K4D9X.bInd G u 1 3 = 0 → K4D9X.bInd G u 1 4 = 0 → K4D9X.bInd G u 1 5 = 0 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 0 → K4D9X.bInd G u 2 5 = 0 → K4D9X.bInd G u 3 4 = 0 → K4D9X.bInd G u 3 5 = 0 → K4D9X.bInd G u 4 5 = 0 → 5 ≤ (extNbrs C U (u 0)).card → 5 ≤ (extNbrs C U (u 1)).card → 4 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 4 ≤ (extNbrs C U (u 4)).card → 4 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_0 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1)] [5, 5, 4, 4, 4, 4] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_1 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 1 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 0 → K4D9X.bInd G u 3 5 = 0 → K4D9X.bInd G u 4 5 = 0 → 6 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 2 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_1 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_2 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 1 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 0 → K4D9X.bInd G u 4 5 = 0 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 2 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_2 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)] [7, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_3 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 1 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 0 → K4D9X.bInd G u 3 4 = 0 → K4D9X.bInd G u 3 5 = 1 → K4D9X.bInd G u 4 5 = 0 → 6 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 2 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_3 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (3, 5)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_4 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 1 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 0 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 0 → K4D9X.bInd G u 4 5 = 0 → 6 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 2 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_4 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_5 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 1 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 0 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 1 → K4D9X.bInd G u 4 5 = 0 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 2 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_5 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_6 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 0 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 1 → K4D9X.bInd G u 4 5 = 0 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 3 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_6 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_7 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 0 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 1 → K4D9X.bInd G u 4 5 = 1 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 6 ≤ (extNbrs C U (u 2)).card → 5 ≤ (extNbrs C U (u 3)).card → 3 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_7 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_8 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 0 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 1 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 0 → K4D9X.bInd G u 4 5 = 1 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 4 ≤ (extNbrs C U (u 3)).card → 3 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_8 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (4, 5)] [7, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

theorem sl3_9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
    (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    [DecidableRel (edgeInducedGraph G C hC.1).Adj] (e : Nat → V)
    (einj : ∀ a < 3, ∀ b < 3, e a = e b → a = b) (eU : ∀ a < 3, e a ∉ U)
    (hcQ : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ [(0, 1), (0, 2), (1, 2)] a b = true))
    (hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i) :
    K4D9X.bInd G u 0 1 = 1 → K4D9X.bInd G u 0 2 = 1 → K4D9X.bInd G u 0 3 = 1 → K4D9X.bInd G u 0 4 = 1 → K4D9X.bInd G u 0 5 = 1 → K4D9X.bInd G u 1 2 = 1 → K4D9X.bInd G u 1 3 = 0 → K4D9X.bInd G u 1 4 = 1 → K4D9X.bInd G u 1 5 = 1 → K4D9X.bInd G u 2 3 = 0 → K4D9X.bInd G u 2 4 = 1 → K4D9X.bInd G u 2 5 = 0 → K4D9X.bInd G u 3 4 = 1 → K4D9X.bInd G u 3 5 = 1 → K4D9X.bInd G u 4 5 = 1 → 7 ≤ (extNbrs C U (u 0)).card → 6 ≤ (extNbrs C U (u 1)).card → 5 ≤ (extNbrs C U (u 2)).card → 5 ≤ (extNbrs C U (u 3)).card → 3 ≤ (extNbrs C U (u 4)).card → 0 ≤ (extNbrs C U (u 5)).card → False :=
  fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_9 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] [7, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))

end K4D9W61
end
