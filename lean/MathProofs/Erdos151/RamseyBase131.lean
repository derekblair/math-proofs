import MathProofs.Erdos151.RamseyCover131T0V00
import MathProofs.Erdos151.RamseyCover131T0V01
import MathProofs.Erdos151.RamseyCover131T0V02
import MathProofs.Erdos151.RamseyCover131T0V03
import MathProofs.Erdos151.RamseyCover131T0V04
import MathProofs.Erdos151.RamseyCover131T0V05
import MathProofs.Erdos151.RamseyCover131T0V06
import MathProofs.Erdos151.RamseyCover131T0V07
import MathProofs.Erdos151.RamseyCover131T0V08
import MathProofs.Erdos151.RamseyCover131T0V09
import MathProofs.Erdos151.RamseyCover131T0V10
import MathProofs.Erdos151.RamseyCover131T0V11
import MathProofs.Erdos151.RamseyCover131T0V12
import MathProofs.Erdos151.RamseyCover131T1V00
import MathProofs.Erdos151.RamseyCover131T1V01
import MathProofs.Erdos151.RamseyCover131T1V02
import MathProofs.Erdos151.RamseyCover131T1V03
import MathProofs.Erdos151.RamseyCover131T1V04
import MathProofs.Erdos151.RamseyCover131T1V05
import MathProofs.Erdos151.RamseyCover131T1V06
import MathProofs.Erdos151.RamseyCover131T1V07
import MathProofs.Erdos151.RamseyCover131T1V08
import MathProofs.Erdos151.RamseyCover131T1V09
import MathProofs.Erdos151.RamseyCover131T2V00
import MathProofs.Erdos151.RamseyCover131T2V01
import MathProofs.Erdos151.RamseyCover131T2V02
import MathProofs.Erdos151.RamseyCover131T2V03
import MathProofs.Erdos151.RamseyCover131T2V04
import MathProofs.Erdos151.RamseyCover131T2V05

/-! The count triples (8, 16, 36), (8, 17, 36) and (7, 19, 36) are excluded at
every edge count up to 131. With 36 incidences and rows of at least six, every row has six
entries, no label has more than three marks, and at most one vertex carries
three marks. After a renaming of the marks the sizes of the private groups do
not increase. The remaining freedom is the label of three marks and the
multigraph of the pairs, and every such profile is the image of a
representative whose leaves the kernel has checked. No leaf uses the lower bound
on the edge total, so the representatives are refuted at every smaller total. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-- The profiles of the count triple (8, 16, 36) are refuted. -/
theorem Cnt.covered_8_16 : Cnt.Covered 8 16 := by
  intro v hv
  have e : Vec.sorted 16 = [
      [3, 3, 3, 3, 2, 2],
      [3, 3, 3, 3, 3, 1],
      [4, 3, 3, 2, 2, 2],
      [4, 3, 3, 3, 2, 1],
      [4, 3, 3, 3, 3, 0],
      [4, 4, 2, 2, 2, 2],
      [4, 4, 3, 2, 2, 1],
      [4, 4, 3, 3, 1, 1],
      [4, 4, 3, 3, 2, 0],
      [4, 4, 4, 2, 1, 1],
      [4, 4, 4, 2, 2, 0],
      [4, 4, 4, 3, 1, 0],
      [4, 4, 4, 4, 0, 0]] := by
    decide +kernel
  rw [e] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_00_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_01_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_02_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_03_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_04_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_05_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_06_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_07_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_08_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_09_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_10_00, fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun _ => cover0_11_00, fun h => absurd h (by decide)⟩
  rcases List.mem_singleton.mp hv with rfl
  exact ⟨fun _ => cover0_12_00, fun h => absurd h (by decide)⟩

/-- The profiles of the count triple (8, 17, 36) are refuted. -/
theorem Cnt.covered_8_17 : Cnt.Covered 8 17 := by
  intro v hv
  have e : Vec.sorted 17 = [
      [3, 3, 3, 3, 3, 2],
      [4, 3, 3, 3, 2, 2],
      [4, 3, 3, 3, 3, 1],
      [4, 4, 3, 2, 2, 2],
      [4, 4, 3, 3, 2, 1],
      [4, 4, 3, 3, 3, 0],
      [4, 4, 4, 2, 2, 1],
      [4, 4, 4, 3, 1, 1],
      [4, 4, 4, 3, 2, 0],
      [4, 4, 4, 4, 1, 0]] := by
    decide +kernel
  rw [e] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_00⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_01⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_02⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_03⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_04⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_05⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_06⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_07⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover1_08⟩
  rcases List.mem_singleton.mp hv with rfl
  exact ⟨fun h => absurd h (by decide), fun _ => cover1_09⟩

/-- The profiles of the count triple (7, 19, 36) are refuted. -/
theorem Cnt.covered_7_19 : Cnt.Covered 7 19 := by
  intro v hv
  have e : Vec.sorted 19 = [
      [4, 3, 3, 3, 3, 3],
      [4, 4, 3, 3, 3, 2],
      [4, 4, 4, 3, 2, 2],
      [4, 4, 4, 3, 3, 1],
      [4, 4, 4, 4, 2, 1],
      [4, 4, 4, 4, 3, 0]] := by
    decide +kernel
  rw [e] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover2_00⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover2_01⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover2_02⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover2_03⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun h => absurd h (by decide), fun _ => cover2_04⟩
  rcases List.mem_singleton.mp hv with rfl
  exact ⟨fun h => absurd h (by decide), fun _ => cover2_05⟩

/-- One of the count triples (8, 16, 36), (8, 17, 36) and (7, 19, 36) of blanks,
singletons and incidences. -/
def Frozen.BaseTriple (L : Fin 34 → Finset (Fin 6)) : Prop :=
  (((blank L).card = 8 ∧ (once L).card = 16) ∨ ((blank L).card = 8 ∧ (once L).card = 17) ∨
    ((blank L).card = 7 ∧ (once L).card = 19)) ∧ (∑ x, (L x).card) = 36

/-- No labeling with one of the three count triples passes the frozen test with
at most 131 edges. -/
theorem Frozen.base_triples (ok : layerTest 9 6 30 118 134 X L false = true)
    (long : ∀ i, 6 ≤ (row L i).card) (hm : (∑ i, (X i).card) ≤ 262)
    (hc : Frozen.BaseTriple L) : False := by
  obtain ⟨hc, hs⟩ := hc
  rcases hc with ⟨hb, ho⟩ | ⟨hb, ho⟩ | ⟨hb, ho⟩
  · exact Cnt.covered_8_16.no_labeling (by omega) (by omega) (by omega) ok hm long hb ho hs
  · exact Cnt.covered_8_17.no_labeling (by omega) (by omega) (by omega) ok hm long hb ho hs
  · exact Cnt.covered_7_19.no_labeling (by omega) (by omega) (by omega) ok hm long hb ho hs

/-- The field of the inventory test without the three excluded count triples. -/
def PartnerTestBase (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ∀ r : ResidualGraph lo hi X, ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → (∀ x, (X x).card = 7) ∧
      ∀ v, Sharp26 r.graph (dual r.graph univ v)) →
    ∀ L : Fin 34 → Finset (Fin 6), PartnerInventory L (∑ i, (X i).card) → ¬ Frozen.BaseTriple L →
      layerTest 9 6 30 118 134 X L false = false

/-- Up to 131 edges the exclusion of the three count triples closes the field. -/
theorem PartnerTestBase.test {lo hi : ℕ} (hhi : hi ≤ 131) (t : PartnerTestBase lo hi) :
    PartnerTest34 lo hi := by
  intro X r out reg L inv
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    exfalso
    have hm : (∑ i, (X i).card) ≤ 262 := by
      have h := r.upper
      omega
    by_cases hc : Frozen.BaseTriple L
    · exact Frozen.base_triples ok (fun i => (inv.1.1.1.1.1 i).1) hm hc
    · exact absurd (ok.symm.trans (t X r out reg L inv hc)) (by simp)

/-- The four fields after the exclusions up to 131 edges and at 132 edges. -/
structure BaseTests34 : Prop where
  short : OrientedShort34
  sparse : PartnerTestBase 119 130
  first : PartnerTestBase 131 131
  second : PartnerTestOpen 132 132

theorem BaseTests34.silent (t : BaseTests34) : SilentTests34 :=
  ⟨t.short, t.sparse.test (by norm_num), t.first.test le_rfl, t.second⟩

theorem bound_from_base {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : BaseTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_silent G hk n h t.silent

end Erdos151
