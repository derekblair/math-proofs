import MathProofs.Erdos151.RamseyCutFloors
import MathProofs.Erdos151.RamseySevenComplete

/-! Transfer to the critical, unlisted and partner tests. -/
open Finset
open scoped Classical
namespace Erdos151

def eightCutFloor (q : ℕ) : ℕ :=
  if q = 33 then 109 else if q = 34 then 119 else if q = 35 then 131
  else if q = 36 then 143 else edgeFloor 8 q

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Thin.eight_cut_floor (h : Thin G S 8) : 2 * eightCutFloor S.card ≤ mass G S := by
  unfold eightCutFloor
  split_ifs with a b c d
  · exact h.edges33 a
  · exact h.no118 b
  · exact h.edges35 c
  · exact h.edges36 d
  exact (edge_bounds 8 (by decide) h).2

theorem Thin.edges42 (h : Thin G S 9) (n : S.card = 42) : 350 ≤ mass G S :=
  h.raise_floor (e := 175) n eightCutFloor (fun _ u => (h.away u).eight_cut_floor)
    13 241 (by decide) (by decide) (by decide +kernel)

theorem Thin.edges43 (h : Thin G S 9) (n : S.card = 43) : 378 ≤ mass G S :=
  h.raise_floor (e := 189) n eightCutFloor (fun _ u => (h.away u).eight_cut_floor)
    15 245 (by decide) (by decide) (by decide +kernel)

set_option synthInstance.maxSize 2048 in
theorem unlisted109 (h : UnlistedTest examples33 7 109 121) :
    UnlistedTest examples33 7 108 121 := by
  intro X r out needs L
  cases ok : layerTest 9 7 30 108 121 X L with
  | false => rfl
  | true =>
    have fail := h X r.at109 out needs L
    have pass : layerTest 9 7 30 109 121 X L = true := by
      unfold layerTest at ok ⊢
      rw [decide_eq_true_eq] at ok ⊢
      obtain ⟨a,b,c,d,e,f,_,g,i⟩ := ok
      exact ⟨a,b,c,d,e,f,r.at109.lower,g,i⟩
    exact pass.symm.trans fail

theorem critical121 (f : SixFloor 20 44)
    (test : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 121 132 X → Critical X → Contains34 X) :
    CriticalCover132 := fun X r => test X (r.cut121 f)

theorem census121 (f : SixFloor 20 44)
    (test : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 121 130 X → Critical X → Contains34 X) :
    Census34 := census_by_witnesses.mpr fun X r => test X (r.cut121 f)

theorem bound_from_twenty (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (floor : SixFloor 20 44)
    (short : OrientedShortFrom 121) (sparse : PartnerTestSeven 121 130)
    (first : PartnerTestSeven 131 131) (second : PartnerTestOpen 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_from_four_triples G hk n h (fun X r => short X (r.cut121 floor)) ?_ first second
  intro X r out _
  have t := r.cut121 floor
  exact sparse X t out (fun m => absurd t.lower (by omega))

end Erdos151
