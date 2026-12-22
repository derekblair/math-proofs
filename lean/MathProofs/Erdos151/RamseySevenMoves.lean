import MathProofs.Erdos151.RamseyCover131T3V04One19And21
import MathProofs.Erdos151.RamseyCover131T3V04One19And28
import MathProofs.Erdos151.RamseyCover131T3V04One19And35
import MathProofs.Erdos151.RamseyCover131T3V04One19And37
import MathProofs.Erdos151.RamseyCover131T3V04One19And44
import MathProofs.Erdos151.RamseyCover131T3V04One19And49
import MathProofs.Erdos151.RamseyCover131T3V04One19And52
import MathProofs.Erdos151.RamseyCover131T3V04One35And37
import MathProofs.Erdos151.RamseyCover131T3V04One35And44
import MathProofs.Erdos151.RamseyCover131T3V04One35And49
import MathProofs.Erdos151.RamseyCover131T3V04One35And52
import MathProofs.Erdos151.RamseyCover131T3V04One49And50
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And21
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And28
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And35
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And37
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And44
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And49
import MathProofs.Erdos151.RamseyCover131T3V05Zero19And52
import MathProofs.Erdos151.RamseyCover131T3V05Zero35And37
import MathProofs.Erdos151.RamseyCover131T3V05Zero35And44
import MathProofs.Erdos151.RamseyCover131T3V05Zero35And49
import MathProofs.Erdos151.RamseyCover131T3V05Zero35And52
import MathProofs.Erdos151.RamseyCover131T3V05Zero49And50
import MathProofs.Erdos151.RamseyCover131T3V01MoveAnchor
import MathProofs.Erdos151.RamseyCover131T3V01MoveDisjoint
import MathProofs.Erdos151.RamseyCover131T3V01MoveDistinct
import MathProofs.Erdos151.RamseyCover131T3V01MoveLast
import MathProofs.Erdos151.RamseyCover131T3V01MoveMiddle
import MathProofs.Erdos151.RamseyCover131T3V01MoveOuter
import MathProofs.Erdos151.RamseyCover131T3V01MoveOverlap
import MathProofs.Erdos151.RamseyCover131T3V04MoveAnchor
import MathProofs.Erdos151.RamseyCover131T3V04MoveDisjoint
import MathProofs.Erdos151.RamseyCover131T3V04MoveDistinct
import MathProofs.Erdos151.RamseyCover131T3V04MoveLast
import MathProofs.Erdos151.RamseyCover131T3V04MoveOuter
import MathProofs.Erdos151.RamseyCover131T3V04MoveOverlap
import MathProofs.Erdos151.RamseyCover131T3V05MoveAnchor
import MathProofs.Erdos151.RamseyCover131T3V05MoveDisjoint
import MathProofs.Erdos151.RamseyCover131T3V05MoveDistinct
import MathProofs.Erdos151.RamseyCover131T3V05MoveLast
import MathProofs.Erdos151.RamseyCover131T3V05MoveOuter
import MathProofs.Erdos151.RamseyCover131T3V05MoveOverlap
import MathProofs.Erdos151.RamseySevenMatch

namespace Erdos151

/-- A permutation preserves both the residual pair degrees and the initial packed key. -/
theorem Cnt.Group.perm {m t : ℕ} {r v ts us : List ℕ}
    (h : Cnt.Group m t r v ts) (p : ts.Perm us) : Cnt.Group m t r v us := by
  have through : Cnt.through ts = Cnt.through us :=
    funext fun a => (p.filter (fun b => Prof.hasBit b a)).length_eq
  have deg : Cnt.degs r v ts = Cnt.degs r v us := by
    unfold Cnt.degs
    rw [through]
  have base : Cnt.base t v ts = Cnt.base t v us := by
    unfold Cnt.base
    rw [(p.map (fun b => (256 : ℕ) ^ b)).sum_eq]
  unfold Cnt.Group at *
  rwa [← deg, ← base]

def Cnt.Moved443332 (ts : List ℕ) : Prop :=
  ts = [11,13] ∨
  ts = [11,14] ∨
  ts = [11,25] ∨
  ts = [11,26] ∨
  ts = [11,41] ∨
  ts = [11,42] ∨
  ts = [11,44] ∨
  ts = [11,56] ∨
  ts = [19,21] ∨
  ts = [19,22] ∨
  ts = [19,25] ∨
  ts = [19,26] ∨
  ts = [19,49] ∨
  ts = [19,50] ∨
  ts = [19,52] ∨
  ts = [19,56] ∨
  ts = [11,52] ∨
  ts = [19,44] ∨
  ts = [11,19] ∨
  ts = [11,35] ∨
  ts = [19,35] ∨
  ts = [11,28] ∨
  ts = [19,28] ∨
  ts = [11,37] ∨
  ts = [11,38] ∨
  ts = [11,49] ∨
  ts = [11,50] ∨
  ts = [19,37] ∨
  ts = [19,38] ∨
  ts = [19,41] ∨
  ts = [19,42] ∨
  ts = [11,21] ∨
  ts = [11,22] ∨
  ts = [13,19] ∨
  ts = [14,19]

theorem Cnt.Moved443332.group {ts : List ℕ} (h : Cnt.Moved443332 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,3,3,3,2] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_13
    · exact cover3_01_moveanchor_1_11_13
    · exact cover3_01_moveanchor_2_11_13
    · exact cover3_01_moveanchor_3_11_13
    · exact cover3_01_moveanchor_4_11_13
    · exact cover3_01_moveanchor_5_11_13
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_14
    · exact cover3_01_moveanchor_1_11_14
    · exact cover3_01_moveanchor_2_11_14
    · exact cover3_01_moveanchor_3_11_14
    · exact cover3_01_moveanchor_4_11_14
    · exact cover3_01_moveanchor_5_11_14
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_25
    · exact cover3_01_moveanchor_1_11_25
    · exact cover3_01_moveanchor_2_11_25
    · exact cover3_01_moveanchor_3_11_25
    · exact cover3_01_moveanchor_4_11_25
    · exact cover3_01_moveanchor_5_11_25
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_26
    · exact cover3_01_moveanchor_1_11_26
    · exact cover3_01_moveanchor_2_11_26
    · exact cover3_01_moveanchor_3_11_26
    · exact cover3_01_moveanchor_4_11_26
    · exact cover3_01_moveanchor_5_11_26
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_41
    · exact cover3_01_moveanchor_1_11_41
    · exact cover3_01_moveanchor_2_11_41
    · exact cover3_01_moveanchor_3_11_41
    · exact cover3_01_moveanchor_4_11_41
    · exact cover3_01_moveanchor_5_11_41
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_42
    · exact cover3_01_moveanchor_1_11_42
    · exact cover3_01_moveanchor_2_11_42
    · exact cover3_01_moveanchor_3_11_42
    · exact cover3_01_moveanchor_4_11_42
    · exact cover3_01_moveanchor_5_11_42
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_44
    · exact cover3_01_moveanchor_1_11_44
    · exact cover3_01_moveanchor_2_11_44
    · exact cover3_01_moveanchor_3_11_44
    · exact cover3_01_moveanchor_4_11_44
    · exact cover3_01_moveanchor_5_11_44
  · fin_cases i
    · exact cover3_01_moveanchor_0_11_56
    · exact cover3_01_moveanchor_1_11_56
    · exact cover3_01_moveanchor_2_11_56
    · exact cover3_01_moveanchor_3_11_56
    · exact cover3_01_moveanchor_4_11_56
    · exact cover3_01_moveanchor_5_11_56
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_21
    · exact cover3_01_moveanchor_1_19_21
    · exact cover3_01_moveanchor_2_19_21
    · exact cover3_01_moveanchor_3_19_21
    · exact cover3_01_moveanchor_4_19_21
    · exact cover3_01_moveanchor_5_19_21
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_22
    · exact cover3_01_moveanchor_1_19_22
    · exact cover3_01_moveanchor_2_19_22
    · exact cover3_01_moveanchor_3_19_22
    · exact cover3_01_moveanchor_4_19_22
    · exact cover3_01_moveanchor_5_19_22
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_25
    · exact cover3_01_moveanchor_1_19_25
    · exact cover3_01_moveanchor_2_19_25
    · exact cover3_01_moveanchor_3_19_25
    · exact cover3_01_moveanchor_4_19_25
    · exact cover3_01_moveanchor_5_19_25
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_26
    · exact cover3_01_moveanchor_1_19_26
    · exact cover3_01_moveanchor_2_19_26
    · exact cover3_01_moveanchor_3_19_26
    · exact cover3_01_moveanchor_4_19_26
    · exact cover3_01_moveanchor_5_19_26
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_49
    · exact cover3_01_moveanchor_1_19_49
    · exact cover3_01_moveanchor_2_19_49
    · exact cover3_01_moveanchor_3_19_49
    · exact cover3_01_moveanchor_4_19_49
    · exact cover3_01_moveanchor_5_19_49
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_50
    · exact cover3_01_moveanchor_1_19_50
    · exact cover3_01_moveanchor_2_19_50
    · exact cover3_01_moveanchor_3_19_50
    · exact cover3_01_moveanchor_4_19_50
    · exact cover3_01_moveanchor_5_19_50
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_52
    · exact cover3_01_moveanchor_1_19_52
    · exact cover3_01_moveanchor_2_19_52
    · exact cover3_01_moveanchor_3_19_52
    · exact cover3_01_moveanchor_4_19_52
    · exact cover3_01_moveanchor_5_19_52
  · fin_cases i
    · exact cover3_01_moveanchor_0_19_56
    · exact cover3_01_moveanchor_1_19_56
    · exact cover3_01_moveanchor_2_19_56
    · exact cover3_01_moveanchor_3_19_56
    · exact cover3_01_moveanchor_4_19_56
    · exact cover3_01_moveanchor_5_19_56
  · fin_cases i
    · exact cover3_01_movedisjoint_0_11_52
    · exact cover3_01_movedisjoint_1_11_52
    · exact cover3_01_movedisjoint_2_11_52
    · exact cover3_01_movedisjoint_3_11_52
    · exact cover3_01_movedisjoint_4_11_52
    · exact cover3_01_movedisjoint_5_11_52
  · fin_cases i
    · exact cover3_01_movedisjoint_0_19_44
    · exact cover3_01_movedisjoint_1_19_44
    · exact cover3_01_movedisjoint_2_19_44
    · exact cover3_01_movedisjoint_3_19_44
    · exact cover3_01_movedisjoint_4_19_44
    · exact cover3_01_movedisjoint_5_19_44
  · fin_cases i
    · exact cover3_01_movedistinct_0_11_19
    · exact cover3_01_movedistinct_1_11_19
    · exact cover3_01_movedistinct_2_11_19
    · exact cover3_01_movedistinct_3_11_19
    · exact cover3_01_movedistinct_4_11_19
    · exact cover3_01_movedistinct_5_11_19
  · fin_cases i
    · exact cover3_01_movelast_0_11_35
    · exact cover3_01_movelast_1_11_35
    · exact cover3_01_movelast_2_11_35
    · exact cover3_01_movelast_3_11_35
    · exact cover3_01_movelast_4_11_35
    · exact cover3_01_movelast_5_11_35
  · fin_cases i
    · exact cover3_01_movelast_0_19_35
    · exact cover3_01_movelast_1_19_35
    · exact cover3_01_movelast_2_19_35
    · exact cover3_01_movelast_3_19_35
    · exact cover3_01_movelast_4_19_35
    · exact cover3_01_movelast_5_19_35
  · fin_cases i
    · exact cover3_01_movemiddle_0_11_28
    · exact cover3_01_movemiddle_1_11_28
    · exact cover3_01_movemiddle_2_11_28
    · exact cover3_01_movemiddle_3_11_28
    · exact cover3_01_movemiddle_4_11_28
    · exact cover3_01_movemiddle_5_11_28
  · fin_cases i
    · exact cover3_01_movemiddle_0_19_28
    · exact cover3_01_movemiddle_1_19_28
    · exact cover3_01_movemiddle_2_19_28
    · exact cover3_01_movemiddle_3_19_28
    · exact cover3_01_movemiddle_4_19_28
    · exact cover3_01_movemiddle_5_19_28
  · fin_cases i
    · exact cover3_01_moveouter_0_11_37
    · exact cover3_01_moveouter_1_11_37
    · exact cover3_01_moveouter_2_11_37
    · exact cover3_01_moveouter_3_11_37
    · exact cover3_01_moveouter_4_11_37
    · exact cover3_01_moveouter_5_11_37
  · fin_cases i
    · exact cover3_01_moveouter_0_11_38
    · exact cover3_01_moveouter_1_11_38
    · exact cover3_01_moveouter_2_11_38
    · exact cover3_01_moveouter_3_11_38
    · exact cover3_01_moveouter_4_11_38
    · exact cover3_01_moveouter_5_11_38
  · fin_cases i
    · exact cover3_01_moveouter_0_11_49
    · exact cover3_01_moveouter_1_11_49
    · exact cover3_01_moveouter_2_11_49
    · exact cover3_01_moveouter_3_11_49
    · exact cover3_01_moveouter_4_11_49
    · exact cover3_01_moveouter_5_11_49
  · fin_cases i
    · exact cover3_01_moveouter_0_11_50
    · exact cover3_01_moveouter_1_11_50
    · exact cover3_01_moveouter_2_11_50
    · exact cover3_01_moveouter_3_11_50
    · exact cover3_01_moveouter_4_11_50
    · exact cover3_01_moveouter_5_11_50
  · fin_cases i
    · exact cover3_01_moveouter_0_19_37
    · exact cover3_01_moveouter_1_19_37
    · exact cover3_01_moveouter_2_19_37
    · exact cover3_01_moveouter_3_19_37
    · exact cover3_01_moveouter_4_19_37
    · exact cover3_01_moveouter_5_19_37
  · fin_cases i
    · exact cover3_01_moveouter_0_19_38
    · exact cover3_01_moveouter_1_19_38
    · exact cover3_01_moveouter_2_19_38
    · exact cover3_01_moveouter_3_19_38
    · exact cover3_01_moveouter_4_19_38
    · exact cover3_01_moveouter_5_19_38
  · fin_cases i
    · exact cover3_01_moveouter_0_19_41
    · exact cover3_01_moveouter_1_19_41
    · exact cover3_01_moveouter_2_19_41
    · exact cover3_01_moveouter_3_19_41
    · exact cover3_01_moveouter_4_19_41
    · exact cover3_01_moveouter_5_19_41
  · fin_cases i
    · exact cover3_01_moveouter_0_19_42
    · exact cover3_01_moveouter_1_19_42
    · exact cover3_01_moveouter_2_19_42
    · exact cover3_01_moveouter_3_19_42
    · exact cover3_01_moveouter_4_19_42
    · exact cover3_01_moveouter_5_19_42
  · fin_cases i
    · exact cover3_01_moveoverlap_0_11_21
    · exact cover3_01_moveoverlap_1_11_21
    · exact cover3_01_moveoverlap_2_11_21
    · exact cover3_01_moveoverlap_3_11_21
    · exact cover3_01_moveoverlap_4_11_21
    · exact cover3_01_moveoverlap_5_11_21
  · fin_cases i
    · exact cover3_01_moveoverlap_0_11_22
    · exact cover3_01_moveoverlap_1_11_22
    · exact cover3_01_moveoverlap_2_11_22
    · exact cover3_01_moveoverlap_3_11_22
    · exact cover3_01_moveoverlap_4_11_22
    · exact cover3_01_moveoverlap_5_11_22
  · fin_cases i
    · exact cover3_01_moveoverlap_0_13_19
    · exact cover3_01_moveoverlap_1_13_19
    · exact cover3_01_moveoverlap_2_13_19
    · exact cover3_01_moveoverlap_3_13_19
    · exact cover3_01_moveoverlap_4_13_19
    · exact cover3_01_moveoverlap_5_13_19
  · fin_cases i
    · exact cover3_01_moveoverlap_0_14_19
    · exact cover3_01_moveoverlap_1_14_19
    · exact cover3_01_moveoverlap_2_14_19
    · exact cover3_01_moveoverlap_3_14_19
    · exact cover3_01_moveoverlap_4_14_19
    · exact cover3_01_moveoverlap_5_14_19

def Cnt.TopPairs (ts : List ℕ) : Prop :=
  ts = [11,19] ∨
  ts = [11,25] ∨
  ts = [11,26] ∨
  ts = [11,49] ∨
  ts = [11,50] ∨
  ts = [11,56] ∨
  ts = [13,21] ∨
  ts = [13,25] ∨
  ts = [13,28] ∨
  ts = [13,49] ∨
  ts = [13,52] ∨
  ts = [13,56] ∨
  ts = [14,22] ∨
  ts = [14,26] ∨
  ts = [14,28] ∨
  ts = [14,50] ∨
  ts = [14,52] ∨
  ts = [14,56] ∨
  ts = [11,52] ∨
  ts = [13,50] ∨
  ts = [14,49] ∨
  ts = [11,13] ∨
  ts = [11,14] ∨
  ts = [13,14] ∨
  ts = [11,35] ∨
  ts = [11,41] ∨
  ts = [11,42] ∨
  ts = [13,37] ∨
  ts = [13,41] ∨
  ts = [13,44] ∨
  ts = [14,38] ∨
  ts = [14,42] ∨
  ts = [14,44] ∨
  ts = [11,37] ∨
  ts = [11,38] ∨
  ts = [11,44] ∨
  ts = [13,35] ∨
  ts = [13,38] ∨
  ts = [13,42] ∨
  ts = [14,35] ∨
  ts = [14,37] ∨
  ts = [14,41] ∨
  ts = [11,21] ∨
  ts = [11,22] ∨
  ts = [11,28] ∨
  ts = [13,19] ∨
  ts = [13,22] ∨
  ts = [13,26] ∨
  ts = [14,19] ∨
  ts = [14,21] ∨
  ts = [14,25]

theorem Cnt.TopPairs.group421 {ts : List ℕ} (h : Cnt.TopPairs ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,2,1] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_19
    · exact cover3_04_moveanchor_1_11_19
    · exact cover3_04_moveanchor_2_11_19
    · exact cover3_04_moveanchor_3_11_19
    · exact cover3_04_moveanchor_4_11_19
    · exact cover3_04_moveanchor_5_11_19
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_25
    · exact cover3_04_moveanchor_1_11_25
    · exact cover3_04_moveanchor_2_11_25
    · exact cover3_04_moveanchor_3_11_25
    · exact cover3_04_moveanchor_4_11_25
    · exact cover3_04_moveanchor_5_11_25
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_26
    · exact cover3_04_moveanchor_1_11_26
    · exact cover3_04_moveanchor_2_11_26
    · exact cover3_04_moveanchor_3_11_26
    · exact cover3_04_moveanchor_4_11_26
    · exact cover3_04_moveanchor_5_11_26
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_49
    · exact cover3_04_moveanchor_1_11_49
    · exact cover3_04_moveanchor_2_11_49
    · exact cover3_04_moveanchor_3_11_49
    · exact cover3_04_moveanchor_4_11_49
    · exact cover3_04_moveanchor_5_11_49
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_50
    · exact cover3_04_moveanchor_1_11_50
    · exact cover3_04_moveanchor_2_11_50
    · exact cover3_04_moveanchor_3_11_50
    · exact cover3_04_moveanchor_4_11_50
    · exact cover3_04_moveanchor_5_11_50
  · fin_cases i
    · exact cover3_04_moveanchor_0_11_56
    · exact cover3_04_moveanchor_1_11_56
    · exact cover3_04_moveanchor_2_11_56
    · exact cover3_04_moveanchor_3_11_56
    · exact cover3_04_moveanchor_4_11_56
    · exact cover3_04_moveanchor_5_11_56
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_21
    · exact cover3_04_moveanchor_1_13_21
    · exact cover3_04_moveanchor_2_13_21
    · exact cover3_04_moveanchor_3_13_21
    · exact cover3_04_moveanchor_4_13_21
    · exact cover3_04_moveanchor_5_13_21
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_25
    · exact cover3_04_moveanchor_1_13_25
    · exact cover3_04_moveanchor_2_13_25
    · exact cover3_04_moveanchor_3_13_25
    · exact cover3_04_moveanchor_4_13_25
    · exact cover3_04_moveanchor_5_13_25
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_28
    · exact cover3_04_moveanchor_1_13_28
    · exact cover3_04_moveanchor_2_13_28
    · exact cover3_04_moveanchor_3_13_28
    · exact cover3_04_moveanchor_4_13_28
    · exact cover3_04_moveanchor_5_13_28
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_49
    · exact cover3_04_moveanchor_1_13_49
    · exact cover3_04_moveanchor_2_13_49
    · exact cover3_04_moveanchor_3_13_49
    · exact cover3_04_moveanchor_4_13_49
    · exact cover3_04_moveanchor_5_13_49
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_52
    · exact cover3_04_moveanchor_1_13_52
    · exact cover3_04_moveanchor_2_13_52
    · exact cover3_04_moveanchor_3_13_52
    · exact cover3_04_moveanchor_4_13_52
    · exact cover3_04_moveanchor_5_13_52
  · fin_cases i
    · exact cover3_04_moveanchor_0_13_56
    · exact cover3_04_moveanchor_1_13_56
    · exact cover3_04_moveanchor_2_13_56
    · exact cover3_04_moveanchor_3_13_56
    · exact cover3_04_moveanchor_4_13_56
    · exact cover3_04_moveanchor_5_13_56
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_22
    · exact cover3_04_moveanchor_1_14_22
    · exact cover3_04_moveanchor_2_14_22
    · exact cover3_04_moveanchor_3_14_22
    · exact cover3_04_moveanchor_4_14_22
    · exact cover3_04_moveanchor_5_14_22
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_26
    · exact cover3_04_moveanchor_1_14_26
    · exact cover3_04_moveanchor_2_14_26
    · exact cover3_04_moveanchor_3_14_26
    · exact cover3_04_moveanchor_4_14_26
    · exact cover3_04_moveanchor_5_14_26
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_28
    · exact cover3_04_moveanchor_1_14_28
    · exact cover3_04_moveanchor_2_14_28
    · exact cover3_04_moveanchor_3_14_28
    · exact cover3_04_moveanchor_4_14_28
    · exact cover3_04_moveanchor_5_14_28
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_50
    · exact cover3_04_moveanchor_1_14_50
    · exact cover3_04_moveanchor_2_14_50
    · exact cover3_04_moveanchor_3_14_50
    · exact cover3_04_moveanchor_4_14_50
    · exact cover3_04_moveanchor_5_14_50
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_52
    · exact cover3_04_moveanchor_1_14_52
    · exact cover3_04_moveanchor_2_14_52
    · exact cover3_04_moveanchor_3_14_52
    · exact cover3_04_moveanchor_4_14_52
    · exact cover3_04_moveanchor_5_14_52
  · fin_cases i
    · exact cover3_04_moveanchor_0_14_56
    · exact cover3_04_moveanchor_1_14_56
    · exact cover3_04_moveanchor_2_14_56
    · exact cover3_04_moveanchor_3_14_56
    · exact cover3_04_moveanchor_4_14_56
    · exact cover3_04_moveanchor_5_14_56
  · fin_cases i
    · exact cover3_04_movedisjoint_0_11_52
    · exact cover3_04_movedisjoint_1_11_52
    · exact cover3_04_movedisjoint_2_11_52
    · exact cover3_04_movedisjoint_3_11_52
    · exact cover3_04_movedisjoint_4_11_52
    · exact cover3_04_movedisjoint_5_11_52
  · fin_cases i
    · exact cover3_04_movedisjoint_0_13_50
    · exact cover3_04_movedisjoint_1_13_50
    · exact cover3_04_movedisjoint_2_13_50
    · exact cover3_04_movedisjoint_3_13_50
    · exact cover3_04_movedisjoint_4_13_50
    · exact cover3_04_movedisjoint_5_13_50
  · fin_cases i
    · exact cover3_04_movedisjoint_0_14_49
    · exact cover3_04_movedisjoint_1_14_49
    · exact cover3_04_movedisjoint_2_14_49
    · exact cover3_04_movedisjoint_3_14_49
    · exact cover3_04_movedisjoint_4_14_49
    · exact cover3_04_movedisjoint_5_14_49
  · fin_cases i
    · exact cover3_04_movedistinct_0_11_13
    · exact cover3_04_movedistinct_1_11_13
    · exact cover3_04_movedistinct_2_11_13
    · exact cover3_04_movedistinct_3_11_13
    · exact cover3_04_movedistinct_4_11_13
    · exact cover3_04_movedistinct_5_11_13
  · fin_cases i
    · exact cover3_04_movedistinct_0_11_14
    · exact cover3_04_movedistinct_1_11_14
    · exact cover3_04_movedistinct_2_11_14
    · exact cover3_04_movedistinct_3_11_14
    · exact cover3_04_movedistinct_4_11_14
    · exact cover3_04_movedistinct_5_11_14
  · fin_cases i
    · exact cover3_04_movedistinct_0_13_14
    · exact cover3_04_movedistinct_1_13_14
    · exact cover3_04_movedistinct_2_13_14
    · exact cover3_04_movedistinct_3_13_14
    · exact cover3_04_movedistinct_4_13_14
    · exact cover3_04_movedistinct_5_13_14
  · fin_cases i
    · exact cover3_04_movelast_0_11_35
    · exact cover3_04_movelast_1_11_35
    · exact cover3_04_movelast_2_11_35
    · exact cover3_04_movelast_3_11_35
    · exact cover3_04_movelast_4_11_35
    · exact cover3_04_movelast_5_11_35
  · fin_cases i
    · exact cover3_04_movelast_0_11_41
    · exact cover3_04_movelast_1_11_41
    · exact cover3_04_movelast_2_11_41
    · exact cover3_04_movelast_3_11_41
    · exact cover3_04_movelast_4_11_41
    · exact cover3_04_movelast_5_11_41
  · fin_cases i
    · exact cover3_04_movelast_0_11_42
    · exact cover3_04_movelast_1_11_42
    · exact cover3_04_movelast_2_11_42
    · exact cover3_04_movelast_3_11_42
    · exact cover3_04_movelast_4_11_42
    · exact cover3_04_movelast_5_11_42
  · fin_cases i
    · exact cover3_04_movelast_0_13_37
    · exact cover3_04_movelast_1_13_37
    · exact cover3_04_movelast_2_13_37
    · exact cover3_04_movelast_3_13_37
    · exact cover3_04_movelast_4_13_37
    · exact cover3_04_movelast_5_13_37
  · fin_cases i
    · exact cover3_04_movelast_0_13_41
    · exact cover3_04_movelast_1_13_41
    · exact cover3_04_movelast_2_13_41
    · exact cover3_04_movelast_3_13_41
    · exact cover3_04_movelast_4_13_41
    · exact cover3_04_movelast_5_13_41
  · fin_cases i
    · exact cover3_04_movelast_0_13_44
    · exact cover3_04_movelast_1_13_44
    · exact cover3_04_movelast_2_13_44
    · exact cover3_04_movelast_3_13_44
    · exact cover3_04_movelast_4_13_44
    · exact cover3_04_movelast_5_13_44
  · fin_cases i
    · exact cover3_04_movelast_0_14_38
    · exact cover3_04_movelast_1_14_38
    · exact cover3_04_movelast_2_14_38
    · exact cover3_04_movelast_3_14_38
    · exact cover3_04_movelast_4_14_38
    · exact cover3_04_movelast_5_14_38
  · fin_cases i
    · exact cover3_04_movelast_0_14_42
    · exact cover3_04_movelast_1_14_42
    · exact cover3_04_movelast_2_14_42
    · exact cover3_04_movelast_3_14_42
    · exact cover3_04_movelast_4_14_42
    · exact cover3_04_movelast_5_14_42
  · fin_cases i
    · exact cover3_04_movelast_0_14_44
    · exact cover3_04_movelast_1_14_44
    · exact cover3_04_movelast_2_14_44
    · exact cover3_04_movelast_3_14_44
    · exact cover3_04_movelast_4_14_44
    · exact cover3_04_movelast_5_14_44
  · fin_cases i
    · exact cover3_04_moveouter_0_11_37
    · exact cover3_04_moveouter_1_11_37
    · exact cover3_04_moveouter_2_11_37
    · exact cover3_04_moveouter_3_11_37
    · exact cover3_04_moveouter_4_11_37
    · exact cover3_04_moveouter_5_11_37
  · fin_cases i
    · exact cover3_04_moveouter_0_11_38
    · exact cover3_04_moveouter_1_11_38
    · exact cover3_04_moveouter_2_11_38
    · exact cover3_04_moveouter_3_11_38
    · exact cover3_04_moveouter_4_11_38
    · exact cover3_04_moveouter_5_11_38
  · fin_cases i
    · exact cover3_04_moveouter_0_11_44
    · exact cover3_04_moveouter_1_11_44
    · exact cover3_04_moveouter_2_11_44
    · exact cover3_04_moveouter_3_11_44
    · exact cover3_04_moveouter_4_11_44
    · exact cover3_04_moveouter_5_11_44
  · fin_cases i
    · exact cover3_04_moveouter_0_13_35
    · exact cover3_04_moveouter_1_13_35
    · exact cover3_04_moveouter_2_13_35
    · exact cover3_04_moveouter_3_13_35
    · exact cover3_04_moveouter_4_13_35
    · exact cover3_04_moveouter_5_13_35
  · fin_cases i
    · exact cover3_04_moveouter_0_13_38
    · exact cover3_04_moveouter_1_13_38
    · exact cover3_04_moveouter_2_13_38
    · exact cover3_04_moveouter_3_13_38
    · exact cover3_04_moveouter_4_13_38
    · exact cover3_04_moveouter_5_13_38
  · fin_cases i
    · exact cover3_04_moveouter_0_13_42
    · exact cover3_04_moveouter_1_13_42
    · exact cover3_04_moveouter_2_13_42
    · exact cover3_04_moveouter_3_13_42
    · exact cover3_04_moveouter_4_13_42
    · exact cover3_04_moveouter_5_13_42
  · fin_cases i
    · exact cover3_04_moveouter_0_14_35
    · exact cover3_04_moveouter_1_14_35
    · exact cover3_04_moveouter_2_14_35
    · exact cover3_04_moveouter_3_14_35
    · exact cover3_04_moveouter_4_14_35
    · exact cover3_04_moveouter_5_14_35
  · fin_cases i
    · exact cover3_04_moveouter_0_14_37
    · exact cover3_04_moveouter_1_14_37
    · exact cover3_04_moveouter_2_14_37
    · exact cover3_04_moveouter_3_14_37
    · exact cover3_04_moveouter_4_14_37
    · exact cover3_04_moveouter_5_14_37
  · fin_cases i
    · exact cover3_04_moveouter_0_14_41
    · exact cover3_04_moveouter_1_14_41
    · exact cover3_04_moveouter_2_14_41
    · exact cover3_04_moveouter_3_14_41
    · exact cover3_04_moveouter_4_14_41
    · exact cover3_04_moveouter_5_14_41
  · fin_cases i
    · exact cover3_04_moveoverlap_0_11_21
    · exact cover3_04_moveoverlap_1_11_21
    · exact cover3_04_moveoverlap_2_11_21
    · exact cover3_04_moveoverlap_3_11_21
    · exact cover3_04_moveoverlap_4_11_21
    · exact cover3_04_moveoverlap_5_11_21
  · fin_cases i
    · exact cover3_04_moveoverlap_0_11_22
    · exact cover3_04_moveoverlap_1_11_22
    · exact cover3_04_moveoverlap_2_11_22
    · exact cover3_04_moveoverlap_3_11_22
    · exact cover3_04_moveoverlap_4_11_22
    · exact cover3_04_moveoverlap_5_11_22
  · fin_cases i
    · exact cover3_04_moveoverlap_0_11_28
    · exact cover3_04_moveoverlap_1_11_28
    · exact cover3_04_moveoverlap_2_11_28
    · exact cover3_04_moveoverlap_3_11_28
    · exact cover3_04_moveoverlap_4_11_28
    · exact cover3_04_moveoverlap_5_11_28
  · fin_cases i
    · exact cover3_04_moveoverlap_0_13_19
    · exact cover3_04_moveoverlap_1_13_19
    · exact cover3_04_moveoverlap_2_13_19
    · exact cover3_04_moveoverlap_3_13_19
    · exact cover3_04_moveoverlap_4_13_19
    · exact cover3_04_moveoverlap_5_13_19
  · fin_cases i
    · exact cover3_04_moveoverlap_0_13_22
    · exact cover3_04_moveoverlap_1_13_22
    · exact cover3_04_moveoverlap_2_13_22
    · exact cover3_04_moveoverlap_3_13_22
    · exact cover3_04_moveoverlap_4_13_22
    · exact cover3_04_moveoverlap_5_13_22
  · fin_cases i
    · exact cover3_04_moveoverlap_0_13_26
    · exact cover3_04_moveoverlap_1_13_26
    · exact cover3_04_moveoverlap_2_13_26
    · exact cover3_04_moveoverlap_3_13_26
    · exact cover3_04_moveoverlap_4_13_26
    · exact cover3_04_moveoverlap_5_13_26
  · fin_cases i
    · exact cover3_04_moveoverlap_0_14_19
    · exact cover3_04_moveoverlap_1_14_19
    · exact cover3_04_moveoverlap_2_14_19
    · exact cover3_04_moveoverlap_3_14_19
    · exact cover3_04_moveoverlap_4_14_19
    · exact cover3_04_moveoverlap_5_14_19
  · fin_cases i
    · exact cover3_04_moveoverlap_0_14_21
    · exact cover3_04_moveoverlap_1_14_21
    · exact cover3_04_moveoverlap_2_14_21
    · exact cover3_04_moveoverlap_3_14_21
    · exact cover3_04_moveoverlap_4_14_21
    · exact cover3_04_moveoverlap_5_14_21
  · fin_cases i
    · exact cover3_04_moveoverlap_0_14_25
    · exact cover3_04_moveoverlap_1_14_25
    · exact cover3_04_moveoverlap_2_14_25
    · exact cover3_04_moveoverlap_3_14_25
    · exact cover3_04_moveoverlap_4_14_25
    · exact cover3_04_moveoverlap_5_14_25

theorem Cnt.TopPairs.group430 {ts : List ℕ} (h : Cnt.TopPairs ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,3,0] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_19
    · exact cover3_05_moveanchor_1_11_19
    · exact cover3_05_moveanchor_2_11_19
    · exact cover3_05_moveanchor_3_11_19
    · exact cover3_05_moveanchor_4_11_19
    · exact cover3_05_moveanchor_5_11_19
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_25
    · exact cover3_05_moveanchor_1_11_25
    · exact cover3_05_moveanchor_2_11_25
    · exact cover3_05_moveanchor_3_11_25
    · exact cover3_05_moveanchor_4_11_25
    · exact cover3_05_moveanchor_5_11_25
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_26
    · exact cover3_05_moveanchor_1_11_26
    · exact cover3_05_moveanchor_2_11_26
    · exact cover3_05_moveanchor_3_11_26
    · exact cover3_05_moveanchor_4_11_26
    · exact cover3_05_moveanchor_5_11_26
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_49
    · exact cover3_05_moveanchor_1_11_49
    · exact cover3_05_moveanchor_2_11_49
    · exact cover3_05_moveanchor_3_11_49
    · exact cover3_05_moveanchor_4_11_49
    · exact cover3_05_moveanchor_5_11_49
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_50
    · exact cover3_05_moveanchor_1_11_50
    · exact cover3_05_moveanchor_2_11_50
    · exact cover3_05_moveanchor_3_11_50
    · exact cover3_05_moveanchor_4_11_50
    · exact cover3_05_moveanchor_5_11_50
  · fin_cases i
    · exact cover3_05_moveanchor_0_11_56
    · exact cover3_05_moveanchor_1_11_56
    · exact cover3_05_moveanchor_2_11_56
    · exact cover3_05_moveanchor_3_11_56
    · exact cover3_05_moveanchor_4_11_56
    · exact cover3_05_moveanchor_5_11_56
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_21
    · exact cover3_05_moveanchor_1_13_21
    · exact cover3_05_moveanchor_2_13_21
    · exact cover3_05_moveanchor_3_13_21
    · exact cover3_05_moveanchor_4_13_21
    · exact cover3_05_moveanchor_5_13_21
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_25
    · exact cover3_05_moveanchor_1_13_25
    · exact cover3_05_moveanchor_2_13_25
    · exact cover3_05_moveanchor_3_13_25
    · exact cover3_05_moveanchor_4_13_25
    · exact cover3_05_moveanchor_5_13_25
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_28
    · exact cover3_05_moveanchor_1_13_28
    · exact cover3_05_moveanchor_2_13_28
    · exact cover3_05_moveanchor_3_13_28
    · exact cover3_05_moveanchor_4_13_28
    · exact cover3_05_moveanchor_5_13_28
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_49
    · exact cover3_05_moveanchor_1_13_49
    · exact cover3_05_moveanchor_2_13_49
    · exact cover3_05_moveanchor_3_13_49
    · exact cover3_05_moveanchor_4_13_49
    · exact cover3_05_moveanchor_5_13_49
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_52
    · exact cover3_05_moveanchor_1_13_52
    · exact cover3_05_moveanchor_2_13_52
    · exact cover3_05_moveanchor_3_13_52
    · exact cover3_05_moveanchor_4_13_52
    · exact cover3_05_moveanchor_5_13_52
  · fin_cases i
    · exact cover3_05_moveanchor_0_13_56
    · exact cover3_05_moveanchor_1_13_56
    · exact cover3_05_moveanchor_2_13_56
    · exact cover3_05_moveanchor_3_13_56
    · exact cover3_05_moveanchor_4_13_56
    · exact cover3_05_moveanchor_5_13_56
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_22
    · exact cover3_05_moveanchor_1_14_22
    · exact cover3_05_moveanchor_2_14_22
    · exact cover3_05_moveanchor_3_14_22
    · exact cover3_05_moveanchor_4_14_22
    · exact cover3_05_moveanchor_5_14_22
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_26
    · exact cover3_05_moveanchor_1_14_26
    · exact cover3_05_moveanchor_2_14_26
    · exact cover3_05_moveanchor_3_14_26
    · exact cover3_05_moveanchor_4_14_26
    · exact cover3_05_moveanchor_5_14_26
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_28
    · exact cover3_05_moveanchor_1_14_28
    · exact cover3_05_moveanchor_2_14_28
    · exact cover3_05_moveanchor_3_14_28
    · exact cover3_05_moveanchor_4_14_28
    · exact cover3_05_moveanchor_5_14_28
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_50
    · exact cover3_05_moveanchor_1_14_50
    · exact cover3_05_moveanchor_2_14_50
    · exact cover3_05_moveanchor_3_14_50
    · exact cover3_05_moveanchor_4_14_50
    · exact cover3_05_moveanchor_5_14_50
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_52
    · exact cover3_05_moveanchor_1_14_52
    · exact cover3_05_moveanchor_2_14_52
    · exact cover3_05_moveanchor_3_14_52
    · exact cover3_05_moveanchor_4_14_52
    · exact cover3_05_moveanchor_5_14_52
  · fin_cases i
    · exact cover3_05_moveanchor_0_14_56
    · exact cover3_05_moveanchor_1_14_56
    · exact cover3_05_moveanchor_2_14_56
    · exact cover3_05_moveanchor_3_14_56
    · exact cover3_05_moveanchor_4_14_56
    · exact cover3_05_moveanchor_5_14_56
  · fin_cases i
    · exact cover3_05_movedisjoint_0_11_52
    · exact cover3_05_movedisjoint_1_11_52
    · exact cover3_05_movedisjoint_2_11_52
    · exact cover3_05_movedisjoint_3_11_52
    · exact cover3_05_movedisjoint_4_11_52
    · exact cover3_05_movedisjoint_5_11_52
  · fin_cases i
    · exact cover3_05_movedisjoint_0_13_50
    · exact cover3_05_movedisjoint_1_13_50
    · exact cover3_05_movedisjoint_2_13_50
    · exact cover3_05_movedisjoint_3_13_50
    · exact cover3_05_movedisjoint_4_13_50
    · exact cover3_05_movedisjoint_5_13_50
  · fin_cases i
    · exact cover3_05_movedisjoint_0_14_49
    · exact cover3_05_movedisjoint_1_14_49
    · exact cover3_05_movedisjoint_2_14_49
    · exact cover3_05_movedisjoint_3_14_49
    · exact cover3_05_movedisjoint_4_14_49
    · exact cover3_05_movedisjoint_5_14_49
  · fin_cases i
    · exact cover3_05_movedistinct_0_11_13
    · exact cover3_05_movedistinct_1_11_13
    · exact cover3_05_movedistinct_2_11_13
    · exact cover3_05_movedistinct_3_11_13
    · exact cover3_05_movedistinct_4_11_13
    · exact cover3_05_movedistinct_5_11_13
  · fin_cases i
    · exact cover3_05_movedistinct_0_11_14
    · exact cover3_05_movedistinct_1_11_14
    · exact cover3_05_movedistinct_2_11_14
    · exact cover3_05_movedistinct_3_11_14
    · exact cover3_05_movedistinct_4_11_14
    · exact cover3_05_movedistinct_5_11_14
  · fin_cases i
    · exact cover3_05_movedistinct_0_13_14
    · exact cover3_05_movedistinct_1_13_14
    · exact cover3_05_movedistinct_2_13_14
    · exact cover3_05_movedistinct_3_13_14
    · exact cover3_05_movedistinct_4_13_14
    · exact cover3_05_movedistinct_5_13_14
  · fin_cases i
    · exact cover3_05_movelast_0_11_35
    · exact cover3_05_movelast_1_11_35
    · exact cover3_05_movelast_2_11_35
    · exact cover3_05_movelast_3_11_35
    · exact cover3_05_movelast_4_11_35
    · exact cover3_05_movelast_5_11_35
  · fin_cases i
    · exact cover3_05_movelast_0_11_41
    · exact cover3_05_movelast_1_11_41
    · exact cover3_05_movelast_2_11_41
    · exact cover3_05_movelast_3_11_41
    · exact cover3_05_movelast_4_11_41
    · exact cover3_05_movelast_5_11_41
  · fin_cases i
    · exact cover3_05_movelast_0_11_42
    · exact cover3_05_movelast_1_11_42
    · exact cover3_05_movelast_2_11_42
    · exact cover3_05_movelast_3_11_42
    · exact cover3_05_movelast_4_11_42
    · exact cover3_05_movelast_5_11_42
  · fin_cases i
    · exact cover3_05_movelast_0_13_37
    · exact cover3_05_movelast_1_13_37
    · exact cover3_05_movelast_2_13_37
    · exact cover3_05_movelast_3_13_37
    · exact cover3_05_movelast_4_13_37
    · exact cover3_05_movelast_5_13_37
  · fin_cases i
    · exact cover3_05_movelast_0_13_41
    · exact cover3_05_movelast_1_13_41
    · exact cover3_05_movelast_2_13_41
    · exact cover3_05_movelast_3_13_41
    · exact cover3_05_movelast_4_13_41
    · exact cover3_05_movelast_5_13_41
  · fin_cases i
    · exact cover3_05_movelast_0_13_44
    · exact cover3_05_movelast_1_13_44
    · exact cover3_05_movelast_2_13_44
    · exact cover3_05_movelast_3_13_44
    · exact cover3_05_movelast_4_13_44
    · exact cover3_05_movelast_5_13_44
  · fin_cases i
    · exact cover3_05_movelast_0_14_38
    · exact cover3_05_movelast_1_14_38
    · exact cover3_05_movelast_2_14_38
    · exact cover3_05_movelast_3_14_38
    · exact cover3_05_movelast_4_14_38
    · exact cover3_05_movelast_5_14_38
  · fin_cases i
    · exact cover3_05_movelast_0_14_42
    · exact cover3_05_movelast_1_14_42
    · exact cover3_05_movelast_2_14_42
    · exact cover3_05_movelast_3_14_42
    · exact cover3_05_movelast_4_14_42
    · exact cover3_05_movelast_5_14_42
  · fin_cases i
    · exact cover3_05_movelast_0_14_44
    · exact cover3_05_movelast_1_14_44
    · exact cover3_05_movelast_2_14_44
    · exact cover3_05_movelast_3_14_44
    · exact cover3_05_movelast_4_14_44
    · exact cover3_05_movelast_5_14_44
  · fin_cases i
    · exact cover3_05_moveouter_0_11_37
    · exact cover3_05_moveouter_1_11_37
    · exact cover3_05_moveouter_2_11_37
    · exact cover3_05_moveouter_3_11_37
    · exact cover3_05_moveouter_4_11_37
    · exact cover3_05_moveouter_5_11_37
  · fin_cases i
    · exact cover3_05_moveouter_0_11_38
    · exact cover3_05_moveouter_1_11_38
    · exact cover3_05_moveouter_2_11_38
    · exact cover3_05_moveouter_3_11_38
    · exact cover3_05_moveouter_4_11_38
    · exact cover3_05_moveouter_5_11_38
  · fin_cases i
    · exact cover3_05_moveouter_0_11_44
    · exact cover3_05_moveouter_1_11_44
    · exact cover3_05_moveouter_2_11_44
    · exact cover3_05_moveouter_3_11_44
    · exact cover3_05_moveouter_4_11_44
    · exact cover3_05_moveouter_5_11_44
  · fin_cases i
    · exact cover3_05_moveouter_0_13_35
    · exact cover3_05_moveouter_1_13_35
    · exact cover3_05_moveouter_2_13_35
    · exact cover3_05_moveouter_3_13_35
    · exact cover3_05_moveouter_4_13_35
    · exact cover3_05_moveouter_5_13_35
  · fin_cases i
    · exact cover3_05_moveouter_0_13_38
    · exact cover3_05_moveouter_1_13_38
    · exact cover3_05_moveouter_2_13_38
    · exact cover3_05_moveouter_3_13_38
    · exact cover3_05_moveouter_4_13_38
    · exact cover3_05_moveouter_5_13_38
  · fin_cases i
    · exact cover3_05_moveouter_0_13_42
    · exact cover3_05_moveouter_1_13_42
    · exact cover3_05_moveouter_2_13_42
    · exact cover3_05_moveouter_3_13_42
    · exact cover3_05_moveouter_4_13_42
    · exact cover3_05_moveouter_5_13_42
  · fin_cases i
    · exact cover3_05_moveouter_0_14_35
    · exact cover3_05_moveouter_1_14_35
    · exact cover3_05_moveouter_2_14_35
    · exact cover3_05_moveouter_3_14_35
    · exact cover3_05_moveouter_4_14_35
    · exact cover3_05_moveouter_5_14_35
  · fin_cases i
    · exact cover3_05_moveouter_0_14_37
    · exact cover3_05_moveouter_1_14_37
    · exact cover3_05_moveouter_2_14_37
    · exact cover3_05_moveouter_3_14_37
    · exact cover3_05_moveouter_4_14_37
    · exact cover3_05_moveouter_5_14_37
  · fin_cases i
    · exact cover3_05_moveouter_0_14_41
    · exact cover3_05_moveouter_1_14_41
    · exact cover3_05_moveouter_2_14_41
    · exact cover3_05_moveouter_3_14_41
    · exact cover3_05_moveouter_4_14_41
    · exact cover3_05_moveouter_5_14_41
  · fin_cases i
    · exact cover3_05_moveoverlap_0_11_21
    · exact cover3_05_moveoverlap_1_11_21
    · exact cover3_05_moveoverlap_2_11_21
    · exact cover3_05_moveoverlap_3_11_21
    · exact cover3_05_moveoverlap_4_11_21
    · exact cover3_05_moveoverlap_5_11_21
  · fin_cases i
    · exact cover3_05_moveoverlap_0_11_22
    · exact cover3_05_moveoverlap_1_11_22
    · exact cover3_05_moveoverlap_2_11_22
    · exact cover3_05_moveoverlap_3_11_22
    · exact cover3_05_moveoverlap_4_11_22
    · exact cover3_05_moveoverlap_5_11_22
  · fin_cases i
    · exact cover3_05_moveoverlap_0_11_28
    · exact cover3_05_moveoverlap_1_11_28
    · exact cover3_05_moveoverlap_2_11_28
    · exact cover3_05_moveoverlap_3_11_28
    · exact cover3_05_moveoverlap_4_11_28
    · exact cover3_05_moveoverlap_5_11_28
  · fin_cases i
    · exact cover3_05_moveoverlap_0_13_19
    · exact cover3_05_moveoverlap_1_13_19
    · exact cover3_05_moveoverlap_2_13_19
    · exact cover3_05_moveoverlap_3_13_19
    · exact cover3_05_moveoverlap_4_13_19
    · exact cover3_05_moveoverlap_5_13_19
  · fin_cases i
    · exact cover3_05_moveoverlap_0_13_22
    · exact cover3_05_moveoverlap_1_13_22
    · exact cover3_05_moveoverlap_2_13_22
    · exact cover3_05_moveoverlap_3_13_22
    · exact cover3_05_moveoverlap_4_13_22
    · exact cover3_05_moveoverlap_5_13_22
  · fin_cases i
    · exact cover3_05_moveoverlap_0_13_26
    · exact cover3_05_moveoverlap_1_13_26
    · exact cover3_05_moveoverlap_2_13_26
    · exact cover3_05_moveoverlap_3_13_26
    · exact cover3_05_moveoverlap_4_13_26
    · exact cover3_05_moveoverlap_5_13_26
  · fin_cases i
    · exact cover3_05_moveoverlap_0_14_19
    · exact cover3_05_moveoverlap_1_14_19
    · exact cover3_05_moveoverlap_2_14_19
    · exact cover3_05_moveoverlap_3_14_19
    · exact cover3_05_moveoverlap_4_14_19
    · exact cover3_05_moveoverlap_5_14_19
  · fin_cases i
    · exact cover3_05_moveoverlap_0_14_21
    · exact cover3_05_moveoverlap_1_14_21
    · exact cover3_05_moveoverlap_2_14_21
    · exact cover3_05_moveoverlap_3_14_21
    · exact cover3_05_moveoverlap_4_14_21
    · exact cover3_05_moveoverlap_5_14_21
  · fin_cases i
    · exact cover3_05_moveoverlap_0_14_25
    · exact cover3_05_moveoverlap_1_14_25
    · exact cover3_05_moveoverlap_2_14_25
    · exact cover3_05_moveoverlap_3_14_25
    · exact cover3_05_moveoverlap_4_14_25
    · exact cover3_05_moveoverlap_5_14_25

def Cnt.LowerPairs0 (ts : List ℕ) : Prop :=
  ts = [19,21] ∨
  ts = [19,22] ∨
  ts = [19,25] ∨
  ts = [19,26] ∨
  ts = [21,22] ∨
  ts = [21,25] ∨
  ts = [21,28] ∨
  ts = [22,26] ∨
  ts = [22,28] ∨
  ts = [25,26] ∨
  ts = [25,28] ∨
  ts = [26,28] ∨
  ts = [19,28] ∨
  ts = [21,26] ∨
  ts = [22,25] ∨
  ts = [19,35] ∨
  ts = [21,37] ∨
  ts = [22,38] ∨
  ts = [25,41] ∨
  ts = [26,42] ∨
  ts = [28,44] ∨
  ts = [19,37] ∨
  ts = [19,38] ∨
  ts = [19,41] ∨
  ts = [19,42] ∨
  ts = [21,35] ∨
  ts = [21,38] ∨
  ts = [21,41] ∨
  ts = [21,44] ∨
  ts = [22,35] ∨
  ts = [22,37] ∨
  ts = [22,42] ∨
  ts = [22,44] ∨
  ts = [25,35] ∨
  ts = [25,37] ∨
  ts = [25,42] ∨
  ts = [25,44] ∨
  ts = [26,35] ∨
  ts = [26,38] ∨
  ts = [26,41]

theorem Cnt.LowerPairs0.group421 {ts : List ℕ} (h : Cnt.LowerPairs0 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,2,1] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_04_one19_21_0_19_21
    · exact cover3_04_one19_21_1_19_21
    · exact cover3_04_one19_21_2_19_21
    · exact cover3_04_one19_21_3_19_21
    · exact cover3_04_one19_21_4_19_21
    · exact cover3_04_one19_21_5_19_21
  · fin_cases i
    · exact cover3_04_one19_21_0_19_22
    · exact cover3_04_one19_21_1_19_22
    · exact cover3_04_one19_21_2_19_22
    · exact cover3_04_one19_21_3_19_22
    · exact cover3_04_one19_21_4_19_22
    · exact cover3_04_one19_21_5_19_22
  · fin_cases i
    · exact cover3_04_one19_21_0_19_25
    · exact cover3_04_one19_21_1_19_25
    · exact cover3_04_one19_21_2_19_25
    · exact cover3_04_one19_21_3_19_25
    · exact cover3_04_one19_21_4_19_25
    · exact cover3_04_one19_21_5_19_25
  · fin_cases i
    · exact cover3_04_one19_21_0_19_26
    · exact cover3_04_one19_21_1_19_26
    · exact cover3_04_one19_21_2_19_26
    · exact cover3_04_one19_21_3_19_26
    · exact cover3_04_one19_21_4_19_26
    · exact cover3_04_one19_21_5_19_26
  · fin_cases i
    · exact cover3_04_one19_21_0_21_22
    · exact cover3_04_one19_21_1_21_22
    · exact cover3_04_one19_21_2_21_22
    · exact cover3_04_one19_21_3_21_22
    · exact cover3_04_one19_21_4_21_22
    · exact cover3_04_one19_21_5_21_22
  · fin_cases i
    · exact cover3_04_one19_21_0_21_25
    · exact cover3_04_one19_21_1_21_25
    · exact cover3_04_one19_21_2_21_25
    · exact cover3_04_one19_21_3_21_25
    · exact cover3_04_one19_21_4_21_25
    · exact cover3_04_one19_21_5_21_25
  · fin_cases i
    · exact cover3_04_one19_21_0_21_28
    · exact cover3_04_one19_21_1_21_28
    · exact cover3_04_one19_21_2_21_28
    · exact cover3_04_one19_21_3_21_28
    · exact cover3_04_one19_21_4_21_28
    · exact cover3_04_one19_21_5_21_28
  · fin_cases i
    · exact cover3_04_one19_21_0_22_26
    · exact cover3_04_one19_21_1_22_26
    · exact cover3_04_one19_21_2_22_26
    · exact cover3_04_one19_21_3_22_26
    · exact cover3_04_one19_21_4_22_26
    · exact cover3_04_one19_21_5_22_26
  · fin_cases i
    · exact cover3_04_one19_21_0_22_28
    · exact cover3_04_one19_21_1_22_28
    · exact cover3_04_one19_21_2_22_28
    · exact cover3_04_one19_21_3_22_28
    · exact cover3_04_one19_21_4_22_28
    · exact cover3_04_one19_21_5_22_28
  · fin_cases i
    · exact cover3_04_one19_21_0_25_26
    · exact cover3_04_one19_21_1_25_26
    · exact cover3_04_one19_21_2_25_26
    · exact cover3_04_one19_21_3_25_26
    · exact cover3_04_one19_21_4_25_26
    · exact cover3_04_one19_21_5_25_26
  · fin_cases i
    · exact cover3_04_one19_21_0_25_28
    · exact cover3_04_one19_21_1_25_28
    · exact cover3_04_one19_21_2_25_28
    · exact cover3_04_one19_21_3_25_28
    · exact cover3_04_one19_21_4_25_28
    · exact cover3_04_one19_21_5_25_28
  · fin_cases i
    · exact cover3_04_one19_21_0_26_28
    · exact cover3_04_one19_21_1_26_28
    · exact cover3_04_one19_21_2_26_28
    · exact cover3_04_one19_21_3_26_28
    · exact cover3_04_one19_21_4_26_28
    · exact cover3_04_one19_21_5_26_28
  · fin_cases i
    · exact cover3_04_one19_28_0_19_28
    · exact cover3_04_one19_28_1_19_28
    · exact cover3_04_one19_28_2_19_28
    · exact cover3_04_one19_28_3_19_28
    · exact cover3_04_one19_28_4_19_28
    · exact cover3_04_one19_28_5_19_28
  · fin_cases i
    · exact cover3_04_one19_28_0_21_26
    · exact cover3_04_one19_28_1_21_26
    · exact cover3_04_one19_28_2_21_26
    · exact cover3_04_one19_28_3_21_26
    · exact cover3_04_one19_28_4_21_26
    · exact cover3_04_one19_28_5_21_26
  · fin_cases i
    · exact cover3_04_one19_28_0_22_25
    · exact cover3_04_one19_28_1_22_25
    · exact cover3_04_one19_28_2_22_25
    · exact cover3_04_one19_28_3_22_25
    · exact cover3_04_one19_28_4_22_25
    · exact cover3_04_one19_28_5_22_25
  · fin_cases i
    · exact cover3_04_one19_35_0_19_35
    · exact cover3_04_one19_35_1_19_35
    · exact cover3_04_one19_35_2_19_35
    · exact cover3_04_one19_35_3_19_35
    · exact cover3_04_one19_35_4_19_35
    · exact cover3_04_one19_35_5_19_35
  · fin_cases i
    · exact cover3_04_one19_35_0_21_37
    · exact cover3_04_one19_35_1_21_37
    · exact cover3_04_one19_35_2_21_37
    · exact cover3_04_one19_35_3_21_37
    · exact cover3_04_one19_35_4_21_37
    · exact cover3_04_one19_35_5_21_37
  · fin_cases i
    · exact cover3_04_one19_35_0_22_38
    · exact cover3_04_one19_35_1_22_38
    · exact cover3_04_one19_35_2_22_38
    · exact cover3_04_one19_35_3_22_38
    · exact cover3_04_one19_35_4_22_38
    · exact cover3_04_one19_35_5_22_38
  · fin_cases i
    · exact cover3_04_one19_35_0_25_41
    · exact cover3_04_one19_35_1_25_41
    · exact cover3_04_one19_35_2_25_41
    · exact cover3_04_one19_35_3_25_41
    · exact cover3_04_one19_35_4_25_41
    · exact cover3_04_one19_35_5_25_41
  · fin_cases i
    · exact cover3_04_one19_35_0_26_42
    · exact cover3_04_one19_35_1_26_42
    · exact cover3_04_one19_35_2_26_42
    · exact cover3_04_one19_35_3_26_42
    · exact cover3_04_one19_35_4_26_42
    · exact cover3_04_one19_35_5_26_42
  · fin_cases i
    · exact cover3_04_one19_35_0_28_44
    · exact cover3_04_one19_35_1_28_44
    · exact cover3_04_one19_35_2_28_44
    · exact cover3_04_one19_35_3_28_44
    · exact cover3_04_one19_35_4_28_44
    · exact cover3_04_one19_35_5_28_44
  · fin_cases i
    · exact cover3_04_one19_37_0_19_37
    · exact cover3_04_one19_37_1_19_37
    · exact cover3_04_one19_37_2_19_37
    · exact cover3_04_one19_37_3_19_37
    · exact cover3_04_one19_37_4_19_37
    · exact cover3_04_one19_37_5_19_37
  · fin_cases i
    · exact cover3_04_one19_37_0_19_38
    · exact cover3_04_one19_37_1_19_38
    · exact cover3_04_one19_37_2_19_38
    · exact cover3_04_one19_37_3_19_38
    · exact cover3_04_one19_37_4_19_38
    · exact cover3_04_one19_37_5_19_38
  · fin_cases i
    · exact cover3_04_one19_37_0_19_41
    · exact cover3_04_one19_37_1_19_41
    · exact cover3_04_one19_37_2_19_41
    · exact cover3_04_one19_37_3_19_41
    · exact cover3_04_one19_37_4_19_41
    · exact cover3_04_one19_37_5_19_41
  · fin_cases i
    · exact cover3_04_one19_37_0_19_42
    · exact cover3_04_one19_37_1_19_42
    · exact cover3_04_one19_37_2_19_42
    · exact cover3_04_one19_37_3_19_42
    · exact cover3_04_one19_37_4_19_42
    · exact cover3_04_one19_37_5_19_42
  · fin_cases i
    · exact cover3_04_one19_37_0_21_35
    · exact cover3_04_one19_37_1_21_35
    · exact cover3_04_one19_37_2_21_35
    · exact cover3_04_one19_37_3_21_35
    · exact cover3_04_one19_37_4_21_35
    · exact cover3_04_one19_37_5_21_35
  · fin_cases i
    · exact cover3_04_one19_37_0_21_38
    · exact cover3_04_one19_37_1_21_38
    · exact cover3_04_one19_37_2_21_38
    · exact cover3_04_one19_37_3_21_38
    · exact cover3_04_one19_37_4_21_38
    · exact cover3_04_one19_37_5_21_38
  · fin_cases i
    · exact cover3_04_one19_37_0_21_41
    · exact cover3_04_one19_37_1_21_41
    · exact cover3_04_one19_37_2_21_41
    · exact cover3_04_one19_37_3_21_41
    · exact cover3_04_one19_37_4_21_41
    · exact cover3_04_one19_37_5_21_41
  · fin_cases i
    · exact cover3_04_one19_37_0_21_44
    · exact cover3_04_one19_37_1_21_44
    · exact cover3_04_one19_37_2_21_44
    · exact cover3_04_one19_37_3_21_44
    · exact cover3_04_one19_37_4_21_44
    · exact cover3_04_one19_37_5_21_44
  · fin_cases i
    · exact cover3_04_one19_37_0_22_35
    · exact cover3_04_one19_37_1_22_35
    · exact cover3_04_one19_37_2_22_35
    · exact cover3_04_one19_37_3_22_35
    · exact cover3_04_one19_37_4_22_35
    · exact cover3_04_one19_37_5_22_35
  · fin_cases i
    · exact cover3_04_one19_37_0_22_37
    · exact cover3_04_one19_37_1_22_37
    · exact cover3_04_one19_37_2_22_37
    · exact cover3_04_one19_37_3_22_37
    · exact cover3_04_one19_37_4_22_37
    · exact cover3_04_one19_37_5_22_37
  · fin_cases i
    · exact cover3_04_one19_37_0_22_42
    · exact cover3_04_one19_37_1_22_42
    · exact cover3_04_one19_37_2_22_42
    · exact cover3_04_one19_37_3_22_42
    · exact cover3_04_one19_37_4_22_42
    · exact cover3_04_one19_37_5_22_42
  · fin_cases i
    · exact cover3_04_one19_37_0_22_44
    · exact cover3_04_one19_37_1_22_44
    · exact cover3_04_one19_37_2_22_44
    · exact cover3_04_one19_37_3_22_44
    · exact cover3_04_one19_37_4_22_44
    · exact cover3_04_one19_37_5_22_44
  · fin_cases i
    · exact cover3_04_one19_37_0_25_35
    · exact cover3_04_one19_37_1_25_35
    · exact cover3_04_one19_37_2_25_35
    · exact cover3_04_one19_37_3_25_35
    · exact cover3_04_one19_37_4_25_35
    · exact cover3_04_one19_37_5_25_35
  · fin_cases i
    · exact cover3_04_one19_37_0_25_37
    · exact cover3_04_one19_37_1_25_37
    · exact cover3_04_one19_37_2_25_37
    · exact cover3_04_one19_37_3_25_37
    · exact cover3_04_one19_37_4_25_37
    · exact cover3_04_one19_37_5_25_37
  · fin_cases i
    · exact cover3_04_one19_37_0_25_42
    · exact cover3_04_one19_37_1_25_42
    · exact cover3_04_one19_37_2_25_42
    · exact cover3_04_one19_37_3_25_42
    · exact cover3_04_one19_37_4_25_42
    · exact cover3_04_one19_37_5_25_42
  · fin_cases i
    · exact cover3_04_one19_37_0_25_44
    · exact cover3_04_one19_37_1_25_44
    · exact cover3_04_one19_37_2_25_44
    · exact cover3_04_one19_37_3_25_44
    · exact cover3_04_one19_37_4_25_44
    · exact cover3_04_one19_37_5_25_44
  · fin_cases i
    · exact cover3_04_one19_37_0_26_35
    · exact cover3_04_one19_37_1_26_35
    · exact cover3_04_one19_37_2_26_35
    · exact cover3_04_one19_37_3_26_35
    · exact cover3_04_one19_37_4_26_35
    · exact cover3_04_one19_37_5_26_35
  · fin_cases i
    · exact cover3_04_one19_37_0_26_38
    · exact cover3_04_one19_37_1_26_38
    · exact cover3_04_one19_37_2_26_38
    · exact cover3_04_one19_37_3_26_38
    · exact cover3_04_one19_37_4_26_38
    · exact cover3_04_one19_37_5_26_38
  · fin_cases i
    · exact cover3_04_one19_37_0_26_41
    · exact cover3_04_one19_37_1_26_41
    · exact cover3_04_one19_37_2_26_41
    · exact cover3_04_one19_37_3_26_41
    · exact cover3_04_one19_37_4_26_41
    · exact cover3_04_one19_37_5_26_41

theorem Cnt.LowerPairs0.group430 {ts : List ℕ} (h : Cnt.LowerPairs0 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,3,0] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_05_zero19_21_0_19_21
    · exact cover3_05_zero19_21_1_19_21
    · exact cover3_05_zero19_21_2_19_21
    · exact cover3_05_zero19_21_3_19_21
    · exact cover3_05_zero19_21_4_19_21
    · exact cover3_05_zero19_21_5_19_21
  · fin_cases i
    · exact cover3_05_zero19_21_0_19_22
    · exact cover3_05_zero19_21_1_19_22
    · exact cover3_05_zero19_21_2_19_22
    · exact cover3_05_zero19_21_3_19_22
    · exact cover3_05_zero19_21_4_19_22
    · exact cover3_05_zero19_21_5_19_22
  · fin_cases i
    · exact cover3_05_zero19_21_0_19_25
    · exact cover3_05_zero19_21_1_19_25
    · exact cover3_05_zero19_21_2_19_25
    · exact cover3_05_zero19_21_3_19_25
    · exact cover3_05_zero19_21_4_19_25
    · exact cover3_05_zero19_21_5_19_25
  · fin_cases i
    · exact cover3_05_zero19_21_0_19_26
    · exact cover3_05_zero19_21_1_19_26
    · exact cover3_05_zero19_21_2_19_26
    · exact cover3_05_zero19_21_3_19_26
    · exact cover3_05_zero19_21_4_19_26
    · exact cover3_05_zero19_21_5_19_26
  · fin_cases i
    · exact cover3_05_zero19_21_0_21_22
    · exact cover3_05_zero19_21_1_21_22
    · exact cover3_05_zero19_21_2_21_22
    · exact cover3_05_zero19_21_3_21_22
    · exact cover3_05_zero19_21_4_21_22
    · exact cover3_05_zero19_21_5_21_22
  · fin_cases i
    · exact cover3_05_zero19_21_0_21_25
    · exact cover3_05_zero19_21_1_21_25
    · exact cover3_05_zero19_21_2_21_25
    · exact cover3_05_zero19_21_3_21_25
    · exact cover3_05_zero19_21_4_21_25
    · exact cover3_05_zero19_21_5_21_25
  · fin_cases i
    · exact cover3_05_zero19_21_0_21_28
    · exact cover3_05_zero19_21_1_21_28
    · exact cover3_05_zero19_21_2_21_28
    · exact cover3_05_zero19_21_3_21_28
    · exact cover3_05_zero19_21_4_21_28
    · exact cover3_05_zero19_21_5_21_28
  · fin_cases i
    · exact cover3_05_zero19_21_0_22_26
    · exact cover3_05_zero19_21_1_22_26
    · exact cover3_05_zero19_21_2_22_26
    · exact cover3_05_zero19_21_3_22_26
    · exact cover3_05_zero19_21_4_22_26
    · exact cover3_05_zero19_21_5_22_26
  · fin_cases i
    · exact cover3_05_zero19_21_0_22_28
    · exact cover3_05_zero19_21_1_22_28
    · exact cover3_05_zero19_21_2_22_28
    · exact cover3_05_zero19_21_3_22_28
    · exact cover3_05_zero19_21_4_22_28
    · exact cover3_05_zero19_21_5_22_28
  · fin_cases i
    · exact cover3_05_zero19_21_0_25_26
    · exact cover3_05_zero19_21_1_25_26
    · exact cover3_05_zero19_21_2_25_26
    · exact cover3_05_zero19_21_3_25_26
    · exact cover3_05_zero19_21_4_25_26
    · exact cover3_05_zero19_21_5_25_26
  · fin_cases i
    · exact cover3_05_zero19_21_0_25_28
    · exact cover3_05_zero19_21_1_25_28
    · exact cover3_05_zero19_21_2_25_28
    · exact cover3_05_zero19_21_3_25_28
    · exact cover3_05_zero19_21_4_25_28
    · exact cover3_05_zero19_21_5_25_28
  · fin_cases i
    · exact cover3_05_zero19_21_0_26_28
    · exact cover3_05_zero19_21_1_26_28
    · exact cover3_05_zero19_21_2_26_28
    · exact cover3_05_zero19_21_3_26_28
    · exact cover3_05_zero19_21_4_26_28
    · exact cover3_05_zero19_21_5_26_28
  · fin_cases i
    · exact cover3_05_zero19_28_0_19_28
    · exact cover3_05_zero19_28_1_19_28
    · exact cover3_05_zero19_28_2_19_28
    · exact cover3_05_zero19_28_3_19_28
    · exact cover3_05_zero19_28_4_19_28
    · exact cover3_05_zero19_28_5_19_28
  · fin_cases i
    · exact cover3_05_zero19_28_0_21_26
    · exact cover3_05_zero19_28_1_21_26
    · exact cover3_05_zero19_28_2_21_26
    · exact cover3_05_zero19_28_3_21_26
    · exact cover3_05_zero19_28_4_21_26
    · exact cover3_05_zero19_28_5_21_26
  · fin_cases i
    · exact cover3_05_zero19_28_0_22_25
    · exact cover3_05_zero19_28_1_22_25
    · exact cover3_05_zero19_28_2_22_25
    · exact cover3_05_zero19_28_3_22_25
    · exact cover3_05_zero19_28_4_22_25
    · exact cover3_05_zero19_28_5_22_25
  · fin_cases i
    · exact cover3_05_zero19_35_0_19_35
    · exact cover3_05_zero19_35_1_19_35
    · exact cover3_05_zero19_35_2_19_35
    · exact cover3_05_zero19_35_3_19_35
    · exact cover3_05_zero19_35_4_19_35
    · exact cover3_05_zero19_35_5_19_35
  · fin_cases i
    · exact cover3_05_zero19_35_0_21_37
    · exact cover3_05_zero19_35_1_21_37
    · exact cover3_05_zero19_35_2_21_37
    · exact cover3_05_zero19_35_3_21_37
    · exact cover3_05_zero19_35_4_21_37
    · exact cover3_05_zero19_35_5_21_37
  · fin_cases i
    · exact cover3_05_zero19_35_0_22_38
    · exact cover3_05_zero19_35_1_22_38
    · exact cover3_05_zero19_35_2_22_38
    · exact cover3_05_zero19_35_3_22_38
    · exact cover3_05_zero19_35_4_22_38
    · exact cover3_05_zero19_35_5_22_38
  · fin_cases i
    · exact cover3_05_zero19_35_0_25_41
    · exact cover3_05_zero19_35_1_25_41
    · exact cover3_05_zero19_35_2_25_41
    · exact cover3_05_zero19_35_3_25_41
    · exact cover3_05_zero19_35_4_25_41
    · exact cover3_05_zero19_35_5_25_41
  · fin_cases i
    · exact cover3_05_zero19_35_0_26_42
    · exact cover3_05_zero19_35_1_26_42
    · exact cover3_05_zero19_35_2_26_42
    · exact cover3_05_zero19_35_3_26_42
    · exact cover3_05_zero19_35_4_26_42
    · exact cover3_05_zero19_35_5_26_42
  · fin_cases i
    · exact cover3_05_zero19_35_0_28_44
    · exact cover3_05_zero19_35_1_28_44
    · exact cover3_05_zero19_35_2_28_44
    · exact cover3_05_zero19_35_3_28_44
    · exact cover3_05_zero19_35_4_28_44
    · exact cover3_05_zero19_35_5_28_44
  · fin_cases i
    · exact cover3_05_zero19_37_0_19_37
    · exact cover3_05_zero19_37_1_19_37
    · exact cover3_05_zero19_37_2_19_37
    · exact cover3_05_zero19_37_3_19_37
    · exact cover3_05_zero19_37_4_19_37
    · exact cover3_05_zero19_37_5_19_37
  · fin_cases i
    · exact cover3_05_zero19_37_0_19_38
    · exact cover3_05_zero19_37_1_19_38
    · exact cover3_05_zero19_37_2_19_38
    · exact cover3_05_zero19_37_3_19_38
    · exact cover3_05_zero19_37_4_19_38
    · exact cover3_05_zero19_37_5_19_38
  · fin_cases i
    · exact cover3_05_zero19_37_0_19_41
    · exact cover3_05_zero19_37_1_19_41
    · exact cover3_05_zero19_37_2_19_41
    · exact cover3_05_zero19_37_3_19_41
    · exact cover3_05_zero19_37_4_19_41
    · exact cover3_05_zero19_37_5_19_41
  · fin_cases i
    · exact cover3_05_zero19_37_0_19_42
    · exact cover3_05_zero19_37_1_19_42
    · exact cover3_05_zero19_37_2_19_42
    · exact cover3_05_zero19_37_3_19_42
    · exact cover3_05_zero19_37_4_19_42
    · exact cover3_05_zero19_37_5_19_42
  · fin_cases i
    · exact cover3_05_zero19_37_0_21_35
    · exact cover3_05_zero19_37_1_21_35
    · exact cover3_05_zero19_37_2_21_35
    · exact cover3_05_zero19_37_3_21_35
    · exact cover3_05_zero19_37_4_21_35
    · exact cover3_05_zero19_37_5_21_35
  · fin_cases i
    · exact cover3_05_zero19_37_0_21_38
    · exact cover3_05_zero19_37_1_21_38
    · exact cover3_05_zero19_37_2_21_38
    · exact cover3_05_zero19_37_3_21_38
    · exact cover3_05_zero19_37_4_21_38
    · exact cover3_05_zero19_37_5_21_38
  · fin_cases i
    · exact cover3_05_zero19_37_0_21_41
    · exact cover3_05_zero19_37_1_21_41
    · exact cover3_05_zero19_37_2_21_41
    · exact cover3_05_zero19_37_3_21_41
    · exact cover3_05_zero19_37_4_21_41
    · exact cover3_05_zero19_37_5_21_41
  · fin_cases i
    · exact cover3_05_zero19_37_0_21_44
    · exact cover3_05_zero19_37_1_21_44
    · exact cover3_05_zero19_37_2_21_44
    · exact cover3_05_zero19_37_3_21_44
    · exact cover3_05_zero19_37_4_21_44
    · exact cover3_05_zero19_37_5_21_44
  · fin_cases i
    · exact cover3_05_zero19_37_0_22_35
    · exact cover3_05_zero19_37_1_22_35
    · exact cover3_05_zero19_37_2_22_35
    · exact cover3_05_zero19_37_3_22_35
    · exact cover3_05_zero19_37_4_22_35
    · exact cover3_05_zero19_37_5_22_35
  · fin_cases i
    · exact cover3_05_zero19_37_0_22_37
    · exact cover3_05_zero19_37_1_22_37
    · exact cover3_05_zero19_37_2_22_37
    · exact cover3_05_zero19_37_3_22_37
    · exact cover3_05_zero19_37_4_22_37
    · exact cover3_05_zero19_37_5_22_37
  · fin_cases i
    · exact cover3_05_zero19_37_0_22_42
    · exact cover3_05_zero19_37_1_22_42
    · exact cover3_05_zero19_37_2_22_42
    · exact cover3_05_zero19_37_3_22_42
    · exact cover3_05_zero19_37_4_22_42
    · exact cover3_05_zero19_37_5_22_42
  · fin_cases i
    · exact cover3_05_zero19_37_0_22_44
    · exact cover3_05_zero19_37_1_22_44
    · exact cover3_05_zero19_37_2_22_44
    · exact cover3_05_zero19_37_3_22_44
    · exact cover3_05_zero19_37_4_22_44
    · exact cover3_05_zero19_37_5_22_44
  · fin_cases i
    · exact cover3_05_zero19_37_0_25_35
    · exact cover3_05_zero19_37_1_25_35
    · exact cover3_05_zero19_37_2_25_35
    · exact cover3_05_zero19_37_3_25_35
    · exact cover3_05_zero19_37_4_25_35
    · exact cover3_05_zero19_37_5_25_35
  · fin_cases i
    · exact cover3_05_zero19_37_0_25_37
    · exact cover3_05_zero19_37_1_25_37
    · exact cover3_05_zero19_37_2_25_37
    · exact cover3_05_zero19_37_3_25_37
    · exact cover3_05_zero19_37_4_25_37
    · exact cover3_05_zero19_37_5_25_37
  · fin_cases i
    · exact cover3_05_zero19_37_0_25_42
    · exact cover3_05_zero19_37_1_25_42
    · exact cover3_05_zero19_37_2_25_42
    · exact cover3_05_zero19_37_3_25_42
    · exact cover3_05_zero19_37_4_25_42
    · exact cover3_05_zero19_37_5_25_42
  · fin_cases i
    · exact cover3_05_zero19_37_0_25_44
    · exact cover3_05_zero19_37_1_25_44
    · exact cover3_05_zero19_37_2_25_44
    · exact cover3_05_zero19_37_3_25_44
    · exact cover3_05_zero19_37_4_25_44
    · exact cover3_05_zero19_37_5_25_44
  · fin_cases i
    · exact cover3_05_zero19_37_0_26_35
    · exact cover3_05_zero19_37_1_26_35
    · exact cover3_05_zero19_37_2_26_35
    · exact cover3_05_zero19_37_3_26_35
    · exact cover3_05_zero19_37_4_26_35
    · exact cover3_05_zero19_37_5_26_35
  · fin_cases i
    · exact cover3_05_zero19_37_0_26_38
    · exact cover3_05_zero19_37_1_26_38
    · exact cover3_05_zero19_37_2_26_38
    · exact cover3_05_zero19_37_3_26_38
    · exact cover3_05_zero19_37_4_26_38
    · exact cover3_05_zero19_37_5_26_38
  · fin_cases i
    · exact cover3_05_zero19_37_0_26_41
    · exact cover3_05_zero19_37_1_26_41
    · exact cover3_05_zero19_37_2_26_41
    · exact cover3_05_zero19_37_3_26_41
    · exact cover3_05_zero19_37_4_26_41
    · exact cover3_05_zero19_37_5_26_41

def Cnt.LowerPairs1 (ts : List ℕ) : Prop :=
  ts = [26,44] ∨
  ts = [28,37] ∨
  ts = [28,38] ∨
  ts = [28,41] ∨
  ts = [28,42] ∨
  ts = [19,44] ∨
  ts = [21,42] ∨
  ts = [22,41] ∨
  ts = [25,38] ∨
  ts = [26,37] ∨
  ts = [28,35] ∨
  ts = [19,49] ∨
  ts = [19,50] ∨
  ts = [21,49] ∨
  ts = [21,52] ∨
  ts = [22,50] ∨
  ts = [22,52] ∨
  ts = [25,49] ∨
  ts = [25,56] ∨
  ts = [26,50] ∨
  ts = [26,56] ∨
  ts = [28,52] ∨
  ts = [28,56] ∨
  ts = [19,52] ∨
  ts = [19,56] ∨
  ts = [21,50] ∨
  ts = [21,56] ∨
  ts = [22,49] ∨
  ts = [22,56] ∨
  ts = [25,50] ∨
  ts = [25,52] ∨
  ts = [26,49] ∨
  ts = [26,52] ∨
  ts = [28,49] ∨
  ts = [28,50] ∨
  ts = [35,37] ∨
  ts = [35,38] ∨
  ts = [35,41] ∨
  ts = [35,42] ∨
  ts = [37,38]

theorem Cnt.LowerPairs1.group421 {ts : List ℕ} (h : Cnt.LowerPairs1 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,2,1] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_04_one19_37_0_26_44
    · exact cover3_04_one19_37_1_26_44
    · exact cover3_04_one19_37_2_26_44
    · exact cover3_04_one19_37_3_26_44
    · exact cover3_04_one19_37_4_26_44
    · exact cover3_04_one19_37_5_26_44
  · fin_cases i
    · exact cover3_04_one19_37_0_28_37
    · exact cover3_04_one19_37_1_28_37
    · exact cover3_04_one19_37_2_28_37
    · exact cover3_04_one19_37_3_28_37
    · exact cover3_04_one19_37_4_28_37
    · exact cover3_04_one19_37_5_28_37
  · fin_cases i
    · exact cover3_04_one19_37_0_28_38
    · exact cover3_04_one19_37_1_28_38
    · exact cover3_04_one19_37_2_28_38
    · exact cover3_04_one19_37_3_28_38
    · exact cover3_04_one19_37_4_28_38
    · exact cover3_04_one19_37_5_28_38
  · fin_cases i
    · exact cover3_04_one19_37_0_28_41
    · exact cover3_04_one19_37_1_28_41
    · exact cover3_04_one19_37_2_28_41
    · exact cover3_04_one19_37_3_28_41
    · exact cover3_04_one19_37_4_28_41
    · exact cover3_04_one19_37_5_28_41
  · fin_cases i
    · exact cover3_04_one19_37_0_28_42
    · exact cover3_04_one19_37_1_28_42
    · exact cover3_04_one19_37_2_28_42
    · exact cover3_04_one19_37_3_28_42
    · exact cover3_04_one19_37_4_28_42
    · exact cover3_04_one19_37_5_28_42
  · fin_cases i
    · exact cover3_04_one19_44_0_19_44
    · exact cover3_04_one19_44_1_19_44
    · exact cover3_04_one19_44_2_19_44
    · exact cover3_04_one19_44_3_19_44
    · exact cover3_04_one19_44_4_19_44
    · exact cover3_04_one19_44_5_19_44
  · fin_cases i
    · exact cover3_04_one19_44_0_21_42
    · exact cover3_04_one19_44_1_21_42
    · exact cover3_04_one19_44_2_21_42
    · exact cover3_04_one19_44_3_21_42
    · exact cover3_04_one19_44_4_21_42
    · exact cover3_04_one19_44_5_21_42
  · fin_cases i
    · exact cover3_04_one19_44_0_22_41
    · exact cover3_04_one19_44_1_22_41
    · exact cover3_04_one19_44_2_22_41
    · exact cover3_04_one19_44_3_22_41
    · exact cover3_04_one19_44_4_22_41
    · exact cover3_04_one19_44_5_22_41
  · fin_cases i
    · exact cover3_04_one19_44_0_25_38
    · exact cover3_04_one19_44_1_25_38
    · exact cover3_04_one19_44_2_25_38
    · exact cover3_04_one19_44_3_25_38
    · exact cover3_04_one19_44_4_25_38
    · exact cover3_04_one19_44_5_25_38
  · fin_cases i
    · exact cover3_04_one19_44_0_26_37
    · exact cover3_04_one19_44_1_26_37
    · exact cover3_04_one19_44_2_26_37
    · exact cover3_04_one19_44_3_26_37
    · exact cover3_04_one19_44_4_26_37
    · exact cover3_04_one19_44_5_26_37
  · fin_cases i
    · exact cover3_04_one19_44_0_28_35
    · exact cover3_04_one19_44_1_28_35
    · exact cover3_04_one19_44_2_28_35
    · exact cover3_04_one19_44_3_28_35
    · exact cover3_04_one19_44_4_28_35
    · exact cover3_04_one19_44_5_28_35
  · fin_cases i
    · exact cover3_04_one19_49_0_19_49
    · exact cover3_04_one19_49_1_19_49
    · exact cover3_04_one19_49_2_19_49
    · exact cover3_04_one19_49_3_19_49
    · exact cover3_04_one19_49_4_19_49
    · exact cover3_04_one19_49_5_19_49
  · fin_cases i
    · exact cover3_04_one19_49_0_19_50
    · exact cover3_04_one19_49_1_19_50
    · exact cover3_04_one19_49_2_19_50
    · exact cover3_04_one19_49_3_19_50
    · exact cover3_04_one19_49_4_19_50
    · exact cover3_04_one19_49_5_19_50
  · fin_cases i
    · exact cover3_04_one19_49_0_21_49
    · exact cover3_04_one19_49_1_21_49
    · exact cover3_04_one19_49_2_21_49
    · exact cover3_04_one19_49_3_21_49
    · exact cover3_04_one19_49_4_21_49
    · exact cover3_04_one19_49_5_21_49
  · fin_cases i
    · exact cover3_04_one19_49_0_21_52
    · exact cover3_04_one19_49_1_21_52
    · exact cover3_04_one19_49_2_21_52
    · exact cover3_04_one19_49_3_21_52
    · exact cover3_04_one19_49_4_21_52
    · exact cover3_04_one19_49_5_21_52
  · fin_cases i
    · exact cover3_04_one19_49_0_22_50
    · exact cover3_04_one19_49_1_22_50
    · exact cover3_04_one19_49_2_22_50
    · exact cover3_04_one19_49_3_22_50
    · exact cover3_04_one19_49_4_22_50
    · exact cover3_04_one19_49_5_22_50
  · fin_cases i
    · exact cover3_04_one19_49_0_22_52
    · exact cover3_04_one19_49_1_22_52
    · exact cover3_04_one19_49_2_22_52
    · exact cover3_04_one19_49_3_22_52
    · exact cover3_04_one19_49_4_22_52
    · exact cover3_04_one19_49_5_22_52
  · fin_cases i
    · exact cover3_04_one19_49_0_25_49
    · exact cover3_04_one19_49_1_25_49
    · exact cover3_04_one19_49_2_25_49
    · exact cover3_04_one19_49_3_25_49
    · exact cover3_04_one19_49_4_25_49
    · exact cover3_04_one19_49_5_25_49
  · fin_cases i
    · exact cover3_04_one19_49_0_25_56
    · exact cover3_04_one19_49_1_25_56
    · exact cover3_04_one19_49_2_25_56
    · exact cover3_04_one19_49_3_25_56
    · exact cover3_04_one19_49_4_25_56
    · exact cover3_04_one19_49_5_25_56
  · fin_cases i
    · exact cover3_04_one19_49_0_26_50
    · exact cover3_04_one19_49_1_26_50
    · exact cover3_04_one19_49_2_26_50
    · exact cover3_04_one19_49_3_26_50
    · exact cover3_04_one19_49_4_26_50
    · exact cover3_04_one19_49_5_26_50
  · fin_cases i
    · exact cover3_04_one19_49_0_26_56
    · exact cover3_04_one19_49_1_26_56
    · exact cover3_04_one19_49_2_26_56
    · exact cover3_04_one19_49_3_26_56
    · exact cover3_04_one19_49_4_26_56
    · exact cover3_04_one19_49_5_26_56
  · fin_cases i
    · exact cover3_04_one19_49_0_28_52
    · exact cover3_04_one19_49_1_28_52
    · exact cover3_04_one19_49_2_28_52
    · exact cover3_04_one19_49_3_28_52
    · exact cover3_04_one19_49_4_28_52
    · exact cover3_04_one19_49_5_28_52
  · fin_cases i
    · exact cover3_04_one19_49_0_28_56
    · exact cover3_04_one19_49_1_28_56
    · exact cover3_04_one19_49_2_28_56
    · exact cover3_04_one19_49_3_28_56
    · exact cover3_04_one19_49_4_28_56
    · exact cover3_04_one19_49_5_28_56
  · fin_cases i
    · exact cover3_04_one19_52_0_19_52
    · exact cover3_04_one19_52_1_19_52
    · exact cover3_04_one19_52_2_19_52
    · exact cover3_04_one19_52_3_19_52
    · exact cover3_04_one19_52_4_19_52
    · exact cover3_04_one19_52_5_19_52
  · fin_cases i
    · exact cover3_04_one19_52_0_19_56
    · exact cover3_04_one19_52_1_19_56
    · exact cover3_04_one19_52_2_19_56
    · exact cover3_04_one19_52_3_19_56
    · exact cover3_04_one19_52_4_19_56
    · exact cover3_04_one19_52_5_19_56
  · fin_cases i
    · exact cover3_04_one19_52_0_21_50
    · exact cover3_04_one19_52_1_21_50
    · exact cover3_04_one19_52_2_21_50
    · exact cover3_04_one19_52_3_21_50
    · exact cover3_04_one19_52_4_21_50
    · exact cover3_04_one19_52_5_21_50
  · fin_cases i
    · exact cover3_04_one19_52_0_21_56
    · exact cover3_04_one19_52_1_21_56
    · exact cover3_04_one19_52_2_21_56
    · exact cover3_04_one19_52_3_21_56
    · exact cover3_04_one19_52_4_21_56
    · exact cover3_04_one19_52_5_21_56
  · fin_cases i
    · exact cover3_04_one19_52_0_22_49
    · exact cover3_04_one19_52_1_22_49
    · exact cover3_04_one19_52_2_22_49
    · exact cover3_04_one19_52_3_22_49
    · exact cover3_04_one19_52_4_22_49
    · exact cover3_04_one19_52_5_22_49
  · fin_cases i
    · exact cover3_04_one19_52_0_22_56
    · exact cover3_04_one19_52_1_22_56
    · exact cover3_04_one19_52_2_22_56
    · exact cover3_04_one19_52_3_22_56
    · exact cover3_04_one19_52_4_22_56
    · exact cover3_04_one19_52_5_22_56
  · fin_cases i
    · exact cover3_04_one19_52_0_25_50
    · exact cover3_04_one19_52_1_25_50
    · exact cover3_04_one19_52_2_25_50
    · exact cover3_04_one19_52_3_25_50
    · exact cover3_04_one19_52_4_25_50
    · exact cover3_04_one19_52_5_25_50
  · fin_cases i
    · exact cover3_04_one19_52_0_25_52
    · exact cover3_04_one19_52_1_25_52
    · exact cover3_04_one19_52_2_25_52
    · exact cover3_04_one19_52_3_25_52
    · exact cover3_04_one19_52_4_25_52
    · exact cover3_04_one19_52_5_25_52
  · fin_cases i
    · exact cover3_04_one19_52_0_26_49
    · exact cover3_04_one19_52_1_26_49
    · exact cover3_04_one19_52_2_26_49
    · exact cover3_04_one19_52_3_26_49
    · exact cover3_04_one19_52_4_26_49
    · exact cover3_04_one19_52_5_26_49
  · fin_cases i
    · exact cover3_04_one19_52_0_26_52
    · exact cover3_04_one19_52_1_26_52
    · exact cover3_04_one19_52_2_26_52
    · exact cover3_04_one19_52_3_26_52
    · exact cover3_04_one19_52_4_26_52
    · exact cover3_04_one19_52_5_26_52
  · fin_cases i
    · exact cover3_04_one19_52_0_28_49
    · exact cover3_04_one19_52_1_28_49
    · exact cover3_04_one19_52_2_28_49
    · exact cover3_04_one19_52_3_28_49
    · exact cover3_04_one19_52_4_28_49
    · exact cover3_04_one19_52_5_28_49
  · fin_cases i
    · exact cover3_04_one19_52_0_28_50
    · exact cover3_04_one19_52_1_28_50
    · exact cover3_04_one19_52_2_28_50
    · exact cover3_04_one19_52_3_28_50
    · exact cover3_04_one19_52_4_28_50
    · exact cover3_04_one19_52_5_28_50
  · fin_cases i
    · exact cover3_04_one35_37_0_35_37
    · exact cover3_04_one35_37_1_35_37
    · exact cover3_04_one35_37_2_35_37
    · exact cover3_04_one35_37_3_35_37
    · exact cover3_04_one35_37_4_35_37
    · exact cover3_04_one35_37_5_35_37
  · fin_cases i
    · exact cover3_04_one35_37_0_35_38
    · exact cover3_04_one35_37_1_35_38
    · exact cover3_04_one35_37_2_35_38
    · exact cover3_04_one35_37_3_35_38
    · exact cover3_04_one35_37_4_35_38
    · exact cover3_04_one35_37_5_35_38
  · fin_cases i
    · exact cover3_04_one35_37_0_35_41
    · exact cover3_04_one35_37_1_35_41
    · exact cover3_04_one35_37_2_35_41
    · exact cover3_04_one35_37_3_35_41
    · exact cover3_04_one35_37_4_35_41
    · exact cover3_04_one35_37_5_35_41
  · fin_cases i
    · exact cover3_04_one35_37_0_35_42
    · exact cover3_04_one35_37_1_35_42
    · exact cover3_04_one35_37_2_35_42
    · exact cover3_04_one35_37_3_35_42
    · exact cover3_04_one35_37_4_35_42
    · exact cover3_04_one35_37_5_35_42
  · fin_cases i
    · exact cover3_04_one35_37_0_37_38
    · exact cover3_04_one35_37_1_37_38
    · exact cover3_04_one35_37_2_37_38
    · exact cover3_04_one35_37_3_37_38
    · exact cover3_04_one35_37_4_37_38
    · exact cover3_04_one35_37_5_37_38

theorem Cnt.LowerPairs1.group430 {ts : List ℕ} (h : Cnt.LowerPairs1 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,3,0] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_05_zero19_37_0_26_44
    · exact cover3_05_zero19_37_1_26_44
    · exact cover3_05_zero19_37_2_26_44
    · exact cover3_05_zero19_37_3_26_44
    · exact cover3_05_zero19_37_4_26_44
    · exact cover3_05_zero19_37_5_26_44
  · fin_cases i
    · exact cover3_05_zero19_37_0_28_37
    · exact cover3_05_zero19_37_1_28_37
    · exact cover3_05_zero19_37_2_28_37
    · exact cover3_05_zero19_37_3_28_37
    · exact cover3_05_zero19_37_4_28_37
    · exact cover3_05_zero19_37_5_28_37
  · fin_cases i
    · exact cover3_05_zero19_37_0_28_38
    · exact cover3_05_zero19_37_1_28_38
    · exact cover3_05_zero19_37_2_28_38
    · exact cover3_05_zero19_37_3_28_38
    · exact cover3_05_zero19_37_4_28_38
    · exact cover3_05_zero19_37_5_28_38
  · fin_cases i
    · exact cover3_05_zero19_37_0_28_41
    · exact cover3_05_zero19_37_1_28_41
    · exact cover3_05_zero19_37_2_28_41
    · exact cover3_05_zero19_37_3_28_41
    · exact cover3_05_zero19_37_4_28_41
    · exact cover3_05_zero19_37_5_28_41
  · fin_cases i
    · exact cover3_05_zero19_37_0_28_42
    · exact cover3_05_zero19_37_1_28_42
    · exact cover3_05_zero19_37_2_28_42
    · exact cover3_05_zero19_37_3_28_42
    · exact cover3_05_zero19_37_4_28_42
    · exact cover3_05_zero19_37_5_28_42
  · fin_cases i
    · exact cover3_05_zero19_44_0_19_44
    · exact cover3_05_zero19_44_1_19_44
    · exact cover3_05_zero19_44_2_19_44
    · exact cover3_05_zero19_44_3_19_44
    · exact cover3_05_zero19_44_4_19_44
    · exact cover3_05_zero19_44_5_19_44
  · fin_cases i
    · exact cover3_05_zero19_44_0_21_42
    · exact cover3_05_zero19_44_1_21_42
    · exact cover3_05_zero19_44_2_21_42
    · exact cover3_05_zero19_44_3_21_42
    · exact cover3_05_zero19_44_4_21_42
    · exact cover3_05_zero19_44_5_21_42
  · fin_cases i
    · exact cover3_05_zero19_44_0_22_41
    · exact cover3_05_zero19_44_1_22_41
    · exact cover3_05_zero19_44_2_22_41
    · exact cover3_05_zero19_44_3_22_41
    · exact cover3_05_zero19_44_4_22_41
    · exact cover3_05_zero19_44_5_22_41
  · fin_cases i
    · exact cover3_05_zero19_44_0_25_38
    · exact cover3_05_zero19_44_1_25_38
    · exact cover3_05_zero19_44_2_25_38
    · exact cover3_05_zero19_44_3_25_38
    · exact cover3_05_zero19_44_4_25_38
    · exact cover3_05_zero19_44_5_25_38
  · fin_cases i
    · exact cover3_05_zero19_44_0_26_37
    · exact cover3_05_zero19_44_1_26_37
    · exact cover3_05_zero19_44_2_26_37
    · exact cover3_05_zero19_44_3_26_37
    · exact cover3_05_zero19_44_4_26_37
    · exact cover3_05_zero19_44_5_26_37
  · fin_cases i
    · exact cover3_05_zero19_44_0_28_35
    · exact cover3_05_zero19_44_1_28_35
    · exact cover3_05_zero19_44_2_28_35
    · exact cover3_05_zero19_44_3_28_35
    · exact cover3_05_zero19_44_4_28_35
    · exact cover3_05_zero19_44_5_28_35
  · fin_cases i
    · exact cover3_05_zero19_49_0_19_49
    · exact cover3_05_zero19_49_1_19_49
    · exact cover3_05_zero19_49_2_19_49
    · exact cover3_05_zero19_49_3_19_49
    · exact cover3_05_zero19_49_4_19_49
    · exact cover3_05_zero19_49_5_19_49
  · fin_cases i
    · exact cover3_05_zero19_49_0_19_50
    · exact cover3_05_zero19_49_1_19_50
    · exact cover3_05_zero19_49_2_19_50
    · exact cover3_05_zero19_49_3_19_50
    · exact cover3_05_zero19_49_4_19_50
    · exact cover3_05_zero19_49_5_19_50
  · fin_cases i
    · exact cover3_05_zero19_49_0_21_49
    · exact cover3_05_zero19_49_1_21_49
    · exact cover3_05_zero19_49_2_21_49
    · exact cover3_05_zero19_49_3_21_49
    · exact cover3_05_zero19_49_4_21_49
    · exact cover3_05_zero19_49_5_21_49
  · fin_cases i
    · exact cover3_05_zero19_49_0_21_52
    · exact cover3_05_zero19_49_1_21_52
    · exact cover3_05_zero19_49_2_21_52
    · exact cover3_05_zero19_49_3_21_52
    · exact cover3_05_zero19_49_4_21_52
    · exact cover3_05_zero19_49_5_21_52
  · fin_cases i
    · exact cover3_05_zero19_49_0_22_50
    · exact cover3_05_zero19_49_1_22_50
    · exact cover3_05_zero19_49_2_22_50
    · exact cover3_05_zero19_49_3_22_50
    · exact cover3_05_zero19_49_4_22_50
    · exact cover3_05_zero19_49_5_22_50
  · fin_cases i
    · exact cover3_05_zero19_49_0_22_52
    · exact cover3_05_zero19_49_1_22_52
    · exact cover3_05_zero19_49_2_22_52
    · exact cover3_05_zero19_49_3_22_52
    · exact cover3_05_zero19_49_4_22_52
    · exact cover3_05_zero19_49_5_22_52
  · fin_cases i
    · exact cover3_05_zero19_49_0_25_49
    · exact cover3_05_zero19_49_1_25_49
    · exact cover3_05_zero19_49_2_25_49
    · exact cover3_05_zero19_49_3_25_49
    · exact cover3_05_zero19_49_4_25_49
    · exact cover3_05_zero19_49_5_25_49
  · fin_cases i
    · exact cover3_05_zero19_49_0_25_56
    · exact cover3_05_zero19_49_1_25_56
    · exact cover3_05_zero19_49_2_25_56
    · exact cover3_05_zero19_49_3_25_56
    · exact cover3_05_zero19_49_4_25_56
    · exact cover3_05_zero19_49_5_25_56
  · fin_cases i
    · exact cover3_05_zero19_49_0_26_50
    · exact cover3_05_zero19_49_1_26_50
    · exact cover3_05_zero19_49_2_26_50
    · exact cover3_05_zero19_49_3_26_50
    · exact cover3_05_zero19_49_4_26_50
    · exact cover3_05_zero19_49_5_26_50
  · fin_cases i
    · exact cover3_05_zero19_49_0_26_56
    · exact cover3_05_zero19_49_1_26_56
    · exact cover3_05_zero19_49_2_26_56
    · exact cover3_05_zero19_49_3_26_56
    · exact cover3_05_zero19_49_4_26_56
    · exact cover3_05_zero19_49_5_26_56
  · fin_cases i
    · exact cover3_05_zero19_49_0_28_52
    · exact cover3_05_zero19_49_1_28_52
    · exact cover3_05_zero19_49_2_28_52
    · exact cover3_05_zero19_49_3_28_52
    · exact cover3_05_zero19_49_4_28_52
    · exact cover3_05_zero19_49_5_28_52
  · fin_cases i
    · exact cover3_05_zero19_49_0_28_56
    · exact cover3_05_zero19_49_1_28_56
    · exact cover3_05_zero19_49_2_28_56
    · exact cover3_05_zero19_49_3_28_56
    · exact cover3_05_zero19_49_4_28_56
    · exact cover3_05_zero19_49_5_28_56
  · fin_cases i
    · exact cover3_05_zero19_52_0_19_52
    · exact cover3_05_zero19_52_1_19_52
    · exact cover3_05_zero19_52_2_19_52
    · exact cover3_05_zero19_52_3_19_52
    · exact cover3_05_zero19_52_4_19_52
    · exact cover3_05_zero19_52_5_19_52
  · fin_cases i
    · exact cover3_05_zero19_52_0_19_56
    · exact cover3_05_zero19_52_1_19_56
    · exact cover3_05_zero19_52_2_19_56
    · exact cover3_05_zero19_52_3_19_56
    · exact cover3_05_zero19_52_4_19_56
    · exact cover3_05_zero19_52_5_19_56
  · fin_cases i
    · exact cover3_05_zero19_52_0_21_50
    · exact cover3_05_zero19_52_1_21_50
    · exact cover3_05_zero19_52_2_21_50
    · exact cover3_05_zero19_52_3_21_50
    · exact cover3_05_zero19_52_4_21_50
    · exact cover3_05_zero19_52_5_21_50
  · fin_cases i
    · exact cover3_05_zero19_52_0_21_56
    · exact cover3_05_zero19_52_1_21_56
    · exact cover3_05_zero19_52_2_21_56
    · exact cover3_05_zero19_52_3_21_56
    · exact cover3_05_zero19_52_4_21_56
    · exact cover3_05_zero19_52_5_21_56
  · fin_cases i
    · exact cover3_05_zero19_52_0_22_49
    · exact cover3_05_zero19_52_1_22_49
    · exact cover3_05_zero19_52_2_22_49
    · exact cover3_05_zero19_52_3_22_49
    · exact cover3_05_zero19_52_4_22_49
    · exact cover3_05_zero19_52_5_22_49
  · fin_cases i
    · exact cover3_05_zero19_52_0_22_56
    · exact cover3_05_zero19_52_1_22_56
    · exact cover3_05_zero19_52_2_22_56
    · exact cover3_05_zero19_52_3_22_56
    · exact cover3_05_zero19_52_4_22_56
    · exact cover3_05_zero19_52_5_22_56
  · fin_cases i
    · exact cover3_05_zero19_52_0_25_50
    · exact cover3_05_zero19_52_1_25_50
    · exact cover3_05_zero19_52_2_25_50
    · exact cover3_05_zero19_52_3_25_50
    · exact cover3_05_zero19_52_4_25_50
    · exact cover3_05_zero19_52_5_25_50
  · fin_cases i
    · exact cover3_05_zero19_52_0_25_52
    · exact cover3_05_zero19_52_1_25_52
    · exact cover3_05_zero19_52_2_25_52
    · exact cover3_05_zero19_52_3_25_52
    · exact cover3_05_zero19_52_4_25_52
    · exact cover3_05_zero19_52_5_25_52
  · fin_cases i
    · exact cover3_05_zero19_52_0_26_49
    · exact cover3_05_zero19_52_1_26_49
    · exact cover3_05_zero19_52_2_26_49
    · exact cover3_05_zero19_52_3_26_49
    · exact cover3_05_zero19_52_4_26_49
    · exact cover3_05_zero19_52_5_26_49
  · fin_cases i
    · exact cover3_05_zero19_52_0_26_52
    · exact cover3_05_zero19_52_1_26_52
    · exact cover3_05_zero19_52_2_26_52
    · exact cover3_05_zero19_52_3_26_52
    · exact cover3_05_zero19_52_4_26_52
    · exact cover3_05_zero19_52_5_26_52
  · fin_cases i
    · exact cover3_05_zero19_52_0_28_49
    · exact cover3_05_zero19_52_1_28_49
    · exact cover3_05_zero19_52_2_28_49
    · exact cover3_05_zero19_52_3_28_49
    · exact cover3_05_zero19_52_4_28_49
    · exact cover3_05_zero19_52_5_28_49
  · fin_cases i
    · exact cover3_05_zero19_52_0_28_50
    · exact cover3_05_zero19_52_1_28_50
    · exact cover3_05_zero19_52_2_28_50
    · exact cover3_05_zero19_52_3_28_50
    · exact cover3_05_zero19_52_4_28_50
    · exact cover3_05_zero19_52_5_28_50
  · fin_cases i
    · exact cover3_05_zero35_37_0_35_37
    · exact cover3_05_zero35_37_1_35_37
    · exact cover3_05_zero35_37_2_35_37
    · exact cover3_05_zero35_37_3_35_37
    · exact cover3_05_zero35_37_4_35_37
    · exact cover3_05_zero35_37_5_35_37
  · fin_cases i
    · exact cover3_05_zero35_37_0_35_38
    · exact cover3_05_zero35_37_1_35_38
    · exact cover3_05_zero35_37_2_35_38
    · exact cover3_05_zero35_37_3_35_38
    · exact cover3_05_zero35_37_4_35_38
    · exact cover3_05_zero35_37_5_35_38
  · fin_cases i
    · exact cover3_05_zero35_37_0_35_41
    · exact cover3_05_zero35_37_1_35_41
    · exact cover3_05_zero35_37_2_35_41
    · exact cover3_05_zero35_37_3_35_41
    · exact cover3_05_zero35_37_4_35_41
    · exact cover3_05_zero35_37_5_35_41
  · fin_cases i
    · exact cover3_05_zero35_37_0_35_42
    · exact cover3_05_zero35_37_1_35_42
    · exact cover3_05_zero35_37_2_35_42
    · exact cover3_05_zero35_37_3_35_42
    · exact cover3_05_zero35_37_4_35_42
    · exact cover3_05_zero35_37_5_35_42
  · fin_cases i
    · exact cover3_05_zero35_37_0_37_38
    · exact cover3_05_zero35_37_1_37_38
    · exact cover3_05_zero35_37_2_37_38
    · exact cover3_05_zero35_37_3_37_38
    · exact cover3_05_zero35_37_4_37_38
    · exact cover3_05_zero35_37_5_37_38

def Cnt.LowerPairs2 (ts : List ℕ) : Prop :=
  ts = [37,41] ∨
  ts = [37,44] ∨
  ts = [38,42] ∨
  ts = [38,44] ∨
  ts = [41,42] ∨
  ts = [41,44] ∨
  ts = [42,44] ∨
  ts = [35,44] ∨
  ts = [37,42] ∨
  ts = [38,41] ∨
  ts = [35,49] ∨
  ts = [35,50] ∨
  ts = [37,49] ∨
  ts = [37,52] ∨
  ts = [38,50] ∨
  ts = [38,52] ∨
  ts = [41,49] ∨
  ts = [41,56] ∨
  ts = [42,50] ∨
  ts = [42,56] ∨
  ts = [44,52] ∨
  ts = [44,56] ∨
  ts = [35,52] ∨
  ts = [35,56] ∨
  ts = [37,50] ∨
  ts = [37,56] ∨
  ts = [38,49] ∨
  ts = [38,56] ∨
  ts = [41,50] ∨
  ts = [41,52] ∨
  ts = [42,49] ∨
  ts = [42,52] ∨
  ts = [44,49] ∨
  ts = [44,50] ∨
  ts = [49,50] ∨
  ts = [49,52] ∨
  ts = [49,56] ∨
  ts = [50,52] ∨
  ts = [50,56] ∨
  ts = [52,56]

theorem Cnt.LowerPairs2.group421 {ts : List ℕ} (h : Cnt.LowerPairs2 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,2,1] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_04_one35_37_0_37_41
    · exact cover3_04_one35_37_1_37_41
    · exact cover3_04_one35_37_2_37_41
    · exact cover3_04_one35_37_3_37_41
    · exact cover3_04_one35_37_4_37_41
    · exact cover3_04_one35_37_5_37_41
  · fin_cases i
    · exact cover3_04_one35_37_0_37_44
    · exact cover3_04_one35_37_1_37_44
    · exact cover3_04_one35_37_2_37_44
    · exact cover3_04_one35_37_3_37_44
    · exact cover3_04_one35_37_4_37_44
    · exact cover3_04_one35_37_5_37_44
  · fin_cases i
    · exact cover3_04_one35_37_0_38_42
    · exact cover3_04_one35_37_1_38_42
    · exact cover3_04_one35_37_2_38_42
    · exact cover3_04_one35_37_3_38_42
    · exact cover3_04_one35_37_4_38_42
    · exact cover3_04_one35_37_5_38_42
  · fin_cases i
    · exact cover3_04_one35_37_0_38_44
    · exact cover3_04_one35_37_1_38_44
    · exact cover3_04_one35_37_2_38_44
    · exact cover3_04_one35_37_3_38_44
    · exact cover3_04_one35_37_4_38_44
    · exact cover3_04_one35_37_5_38_44
  · fin_cases i
    · exact cover3_04_one35_37_0_41_42
    · exact cover3_04_one35_37_1_41_42
    · exact cover3_04_one35_37_2_41_42
    · exact cover3_04_one35_37_3_41_42
    · exact cover3_04_one35_37_4_41_42
    · exact cover3_04_one35_37_5_41_42
  · fin_cases i
    · exact cover3_04_one35_37_0_41_44
    · exact cover3_04_one35_37_1_41_44
    · exact cover3_04_one35_37_2_41_44
    · exact cover3_04_one35_37_3_41_44
    · exact cover3_04_one35_37_4_41_44
    · exact cover3_04_one35_37_5_41_44
  · fin_cases i
    · exact cover3_04_one35_37_0_42_44
    · exact cover3_04_one35_37_1_42_44
    · exact cover3_04_one35_37_2_42_44
    · exact cover3_04_one35_37_3_42_44
    · exact cover3_04_one35_37_4_42_44
    · exact cover3_04_one35_37_5_42_44
  · fin_cases i
    · exact cover3_04_one35_44_0_35_44
    · exact cover3_04_one35_44_1_35_44
    · exact cover3_04_one35_44_2_35_44
    · exact cover3_04_one35_44_3_35_44
    · exact cover3_04_one35_44_4_35_44
    · exact cover3_04_one35_44_5_35_44
  · fin_cases i
    · exact cover3_04_one35_44_0_37_42
    · exact cover3_04_one35_44_1_37_42
    · exact cover3_04_one35_44_2_37_42
    · exact cover3_04_one35_44_3_37_42
    · exact cover3_04_one35_44_4_37_42
    · exact cover3_04_one35_44_5_37_42
  · fin_cases i
    · exact cover3_04_one35_44_0_38_41
    · exact cover3_04_one35_44_1_38_41
    · exact cover3_04_one35_44_2_38_41
    · exact cover3_04_one35_44_3_38_41
    · exact cover3_04_one35_44_4_38_41
    · exact cover3_04_one35_44_5_38_41
  · fin_cases i
    · exact cover3_04_one35_49_0_35_49
    · exact cover3_04_one35_49_1_35_49
    · exact cover3_04_one35_49_2_35_49
    · exact cover3_04_one35_49_3_35_49
    · exact cover3_04_one35_49_4_35_49
    · exact cover3_04_one35_49_5_35_49
  · fin_cases i
    · exact cover3_04_one35_49_0_35_50
    · exact cover3_04_one35_49_1_35_50
    · exact cover3_04_one35_49_2_35_50
    · exact cover3_04_one35_49_3_35_50
    · exact cover3_04_one35_49_4_35_50
    · exact cover3_04_one35_49_5_35_50
  · fin_cases i
    · exact cover3_04_one35_49_0_37_49
    · exact cover3_04_one35_49_1_37_49
    · exact cover3_04_one35_49_2_37_49
    · exact cover3_04_one35_49_3_37_49
    · exact cover3_04_one35_49_4_37_49
    · exact cover3_04_one35_49_5_37_49
  · fin_cases i
    · exact cover3_04_one35_49_0_37_52
    · exact cover3_04_one35_49_1_37_52
    · exact cover3_04_one35_49_2_37_52
    · exact cover3_04_one35_49_3_37_52
    · exact cover3_04_one35_49_4_37_52
    · exact cover3_04_one35_49_5_37_52
  · fin_cases i
    · exact cover3_04_one35_49_0_38_50
    · exact cover3_04_one35_49_1_38_50
    · exact cover3_04_one35_49_2_38_50
    · exact cover3_04_one35_49_3_38_50
    · exact cover3_04_one35_49_4_38_50
    · exact cover3_04_one35_49_5_38_50
  · fin_cases i
    · exact cover3_04_one35_49_0_38_52
    · exact cover3_04_one35_49_1_38_52
    · exact cover3_04_one35_49_2_38_52
    · exact cover3_04_one35_49_3_38_52
    · exact cover3_04_one35_49_4_38_52
    · exact cover3_04_one35_49_5_38_52
  · fin_cases i
    · exact cover3_04_one35_49_0_41_49
    · exact cover3_04_one35_49_1_41_49
    · exact cover3_04_one35_49_2_41_49
    · exact cover3_04_one35_49_3_41_49
    · exact cover3_04_one35_49_4_41_49
    · exact cover3_04_one35_49_5_41_49
  · fin_cases i
    · exact cover3_04_one35_49_0_41_56
    · exact cover3_04_one35_49_1_41_56
    · exact cover3_04_one35_49_2_41_56
    · exact cover3_04_one35_49_3_41_56
    · exact cover3_04_one35_49_4_41_56
    · exact cover3_04_one35_49_5_41_56
  · fin_cases i
    · exact cover3_04_one35_49_0_42_50
    · exact cover3_04_one35_49_1_42_50
    · exact cover3_04_one35_49_2_42_50
    · exact cover3_04_one35_49_3_42_50
    · exact cover3_04_one35_49_4_42_50
    · exact cover3_04_one35_49_5_42_50
  · fin_cases i
    · exact cover3_04_one35_49_0_42_56
    · exact cover3_04_one35_49_1_42_56
    · exact cover3_04_one35_49_2_42_56
    · exact cover3_04_one35_49_3_42_56
    · exact cover3_04_one35_49_4_42_56
    · exact cover3_04_one35_49_5_42_56
  · fin_cases i
    · exact cover3_04_one35_49_0_44_52
    · exact cover3_04_one35_49_1_44_52
    · exact cover3_04_one35_49_2_44_52
    · exact cover3_04_one35_49_3_44_52
    · exact cover3_04_one35_49_4_44_52
    · exact cover3_04_one35_49_5_44_52
  · fin_cases i
    · exact cover3_04_one35_49_0_44_56
    · exact cover3_04_one35_49_1_44_56
    · exact cover3_04_one35_49_2_44_56
    · exact cover3_04_one35_49_3_44_56
    · exact cover3_04_one35_49_4_44_56
    · exact cover3_04_one35_49_5_44_56
  · fin_cases i
    · exact cover3_04_one35_52_0_35_52
    · exact cover3_04_one35_52_1_35_52
    · exact cover3_04_one35_52_2_35_52
    · exact cover3_04_one35_52_3_35_52
    · exact cover3_04_one35_52_4_35_52
    · exact cover3_04_one35_52_5_35_52
  · fin_cases i
    · exact cover3_04_one35_52_0_35_56
    · exact cover3_04_one35_52_1_35_56
    · exact cover3_04_one35_52_2_35_56
    · exact cover3_04_one35_52_3_35_56
    · exact cover3_04_one35_52_4_35_56
    · exact cover3_04_one35_52_5_35_56
  · fin_cases i
    · exact cover3_04_one35_52_0_37_50
    · exact cover3_04_one35_52_1_37_50
    · exact cover3_04_one35_52_2_37_50
    · exact cover3_04_one35_52_3_37_50
    · exact cover3_04_one35_52_4_37_50
    · exact cover3_04_one35_52_5_37_50
  · fin_cases i
    · exact cover3_04_one35_52_0_37_56
    · exact cover3_04_one35_52_1_37_56
    · exact cover3_04_one35_52_2_37_56
    · exact cover3_04_one35_52_3_37_56
    · exact cover3_04_one35_52_4_37_56
    · exact cover3_04_one35_52_5_37_56
  · fin_cases i
    · exact cover3_04_one35_52_0_38_49
    · exact cover3_04_one35_52_1_38_49
    · exact cover3_04_one35_52_2_38_49
    · exact cover3_04_one35_52_3_38_49
    · exact cover3_04_one35_52_4_38_49
    · exact cover3_04_one35_52_5_38_49
  · fin_cases i
    · exact cover3_04_one35_52_0_38_56
    · exact cover3_04_one35_52_1_38_56
    · exact cover3_04_one35_52_2_38_56
    · exact cover3_04_one35_52_3_38_56
    · exact cover3_04_one35_52_4_38_56
    · exact cover3_04_one35_52_5_38_56
  · fin_cases i
    · exact cover3_04_one35_52_0_41_50
    · exact cover3_04_one35_52_1_41_50
    · exact cover3_04_one35_52_2_41_50
    · exact cover3_04_one35_52_3_41_50
    · exact cover3_04_one35_52_4_41_50
    · exact cover3_04_one35_52_5_41_50
  · fin_cases i
    · exact cover3_04_one35_52_0_41_52
    · exact cover3_04_one35_52_1_41_52
    · exact cover3_04_one35_52_2_41_52
    · exact cover3_04_one35_52_3_41_52
    · exact cover3_04_one35_52_4_41_52
    · exact cover3_04_one35_52_5_41_52
  · fin_cases i
    · exact cover3_04_one35_52_0_42_49
    · exact cover3_04_one35_52_1_42_49
    · exact cover3_04_one35_52_2_42_49
    · exact cover3_04_one35_52_3_42_49
    · exact cover3_04_one35_52_4_42_49
    · exact cover3_04_one35_52_5_42_49
  · fin_cases i
    · exact cover3_04_one35_52_0_42_52
    · exact cover3_04_one35_52_1_42_52
    · exact cover3_04_one35_52_2_42_52
    · exact cover3_04_one35_52_3_42_52
    · exact cover3_04_one35_52_4_42_52
    · exact cover3_04_one35_52_5_42_52
  · fin_cases i
    · exact cover3_04_one35_52_0_44_49
    · exact cover3_04_one35_52_1_44_49
    · exact cover3_04_one35_52_2_44_49
    · exact cover3_04_one35_52_3_44_49
    · exact cover3_04_one35_52_4_44_49
    · exact cover3_04_one35_52_5_44_49
  · fin_cases i
    · exact cover3_04_one35_52_0_44_50
    · exact cover3_04_one35_52_1_44_50
    · exact cover3_04_one35_52_2_44_50
    · exact cover3_04_one35_52_3_44_50
    · exact cover3_04_one35_52_4_44_50
    · exact cover3_04_one35_52_5_44_50
  · fin_cases i
    · exact cover3_04_one49_50_0_49_50
    · exact cover3_04_one49_50_1_49_50
    · exact cover3_04_one49_50_2_49_50
    · exact cover3_04_one49_50_3_49_50
    · exact cover3_04_one49_50_4_49_50
    · exact cover3_04_one49_50_5_49_50
  · fin_cases i
    · exact cover3_04_one49_50_0_49_52
    · exact cover3_04_one49_50_1_49_52
    · exact cover3_04_one49_50_2_49_52
    · exact cover3_04_one49_50_3_49_52
    · exact cover3_04_one49_50_4_49_52
    · exact cover3_04_one49_50_5_49_52
  · fin_cases i
    · exact cover3_04_one49_50_0_49_56
    · exact cover3_04_one49_50_1_49_56
    · exact cover3_04_one49_50_2_49_56
    · exact cover3_04_one49_50_3_49_56
    · exact cover3_04_one49_50_4_49_56
    · exact cover3_04_one49_50_5_49_56
  · fin_cases i
    · exact cover3_04_one49_50_0_50_52
    · exact cover3_04_one49_50_1_50_52
    · exact cover3_04_one49_50_2_50_52
    · exact cover3_04_one49_50_3_50_52
    · exact cover3_04_one49_50_4_50_52
    · exact cover3_04_one49_50_5_50_52
  · fin_cases i
    · exact cover3_04_one49_50_0_50_56
    · exact cover3_04_one49_50_1_50_56
    · exact cover3_04_one49_50_2_50_56
    · exact cover3_04_one49_50_3_50_56
    · exact cover3_04_one49_50_4_50_56
    · exact cover3_04_one49_50_5_50_56
  · fin_cases i
    · exact cover3_04_one49_50_0_52_56
    · exact cover3_04_one49_50_1_52_56
    · exact cover3_04_one49_50_2_52_56
    · exact cover3_04_one49_50_3_52_56
    · exact cover3_04_one49_50_4_52_56
    · exact cover3_04_one49_50_5_52_56

theorem Cnt.LowerPairs2.group430 {ts : List ℕ} (h : Cnt.LowerPairs2 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,3,0] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_05_zero35_37_0_37_41
    · exact cover3_05_zero35_37_1_37_41
    · exact cover3_05_zero35_37_2_37_41
    · exact cover3_05_zero35_37_3_37_41
    · exact cover3_05_zero35_37_4_37_41
    · exact cover3_05_zero35_37_5_37_41
  · fin_cases i
    · exact cover3_05_zero35_37_0_37_44
    · exact cover3_05_zero35_37_1_37_44
    · exact cover3_05_zero35_37_2_37_44
    · exact cover3_05_zero35_37_3_37_44
    · exact cover3_05_zero35_37_4_37_44
    · exact cover3_05_zero35_37_5_37_44
  · fin_cases i
    · exact cover3_05_zero35_37_0_38_42
    · exact cover3_05_zero35_37_1_38_42
    · exact cover3_05_zero35_37_2_38_42
    · exact cover3_05_zero35_37_3_38_42
    · exact cover3_05_zero35_37_4_38_42
    · exact cover3_05_zero35_37_5_38_42
  · fin_cases i
    · exact cover3_05_zero35_37_0_38_44
    · exact cover3_05_zero35_37_1_38_44
    · exact cover3_05_zero35_37_2_38_44
    · exact cover3_05_zero35_37_3_38_44
    · exact cover3_05_zero35_37_4_38_44
    · exact cover3_05_zero35_37_5_38_44
  · fin_cases i
    · exact cover3_05_zero35_37_0_41_42
    · exact cover3_05_zero35_37_1_41_42
    · exact cover3_05_zero35_37_2_41_42
    · exact cover3_05_zero35_37_3_41_42
    · exact cover3_05_zero35_37_4_41_42
    · exact cover3_05_zero35_37_5_41_42
  · fin_cases i
    · exact cover3_05_zero35_37_0_41_44
    · exact cover3_05_zero35_37_1_41_44
    · exact cover3_05_zero35_37_2_41_44
    · exact cover3_05_zero35_37_3_41_44
    · exact cover3_05_zero35_37_4_41_44
    · exact cover3_05_zero35_37_5_41_44
  · fin_cases i
    · exact cover3_05_zero35_37_0_42_44
    · exact cover3_05_zero35_37_1_42_44
    · exact cover3_05_zero35_37_2_42_44
    · exact cover3_05_zero35_37_3_42_44
    · exact cover3_05_zero35_37_4_42_44
    · exact cover3_05_zero35_37_5_42_44
  · fin_cases i
    · exact cover3_05_zero35_44_0_35_44
    · exact cover3_05_zero35_44_1_35_44
    · exact cover3_05_zero35_44_2_35_44
    · exact cover3_05_zero35_44_3_35_44
    · exact cover3_05_zero35_44_4_35_44
    · exact cover3_05_zero35_44_5_35_44
  · fin_cases i
    · exact cover3_05_zero35_44_0_37_42
    · exact cover3_05_zero35_44_1_37_42
    · exact cover3_05_zero35_44_2_37_42
    · exact cover3_05_zero35_44_3_37_42
    · exact cover3_05_zero35_44_4_37_42
    · exact cover3_05_zero35_44_5_37_42
  · fin_cases i
    · exact cover3_05_zero35_44_0_38_41
    · exact cover3_05_zero35_44_1_38_41
    · exact cover3_05_zero35_44_2_38_41
    · exact cover3_05_zero35_44_3_38_41
    · exact cover3_05_zero35_44_4_38_41
    · exact cover3_05_zero35_44_5_38_41
  · fin_cases i
    · exact cover3_05_zero35_49_0_35_49
    · exact cover3_05_zero35_49_1_35_49
    · exact cover3_05_zero35_49_2_35_49
    · exact cover3_05_zero35_49_3_35_49
    · exact cover3_05_zero35_49_4_35_49
    · exact cover3_05_zero35_49_5_35_49
  · fin_cases i
    · exact cover3_05_zero35_49_0_35_50
    · exact cover3_05_zero35_49_1_35_50
    · exact cover3_05_zero35_49_2_35_50
    · exact cover3_05_zero35_49_3_35_50
    · exact cover3_05_zero35_49_4_35_50
    · exact cover3_05_zero35_49_5_35_50
  · fin_cases i
    · exact cover3_05_zero35_49_0_37_49
    · exact cover3_05_zero35_49_1_37_49
    · exact cover3_05_zero35_49_2_37_49
    · exact cover3_05_zero35_49_3_37_49
    · exact cover3_05_zero35_49_4_37_49
    · exact cover3_05_zero35_49_5_37_49
  · fin_cases i
    · exact cover3_05_zero35_49_0_37_52
    · exact cover3_05_zero35_49_1_37_52
    · exact cover3_05_zero35_49_2_37_52
    · exact cover3_05_zero35_49_3_37_52
    · exact cover3_05_zero35_49_4_37_52
    · exact cover3_05_zero35_49_5_37_52
  · fin_cases i
    · exact cover3_05_zero35_49_0_38_50
    · exact cover3_05_zero35_49_1_38_50
    · exact cover3_05_zero35_49_2_38_50
    · exact cover3_05_zero35_49_3_38_50
    · exact cover3_05_zero35_49_4_38_50
    · exact cover3_05_zero35_49_5_38_50
  · fin_cases i
    · exact cover3_05_zero35_49_0_38_52
    · exact cover3_05_zero35_49_1_38_52
    · exact cover3_05_zero35_49_2_38_52
    · exact cover3_05_zero35_49_3_38_52
    · exact cover3_05_zero35_49_4_38_52
    · exact cover3_05_zero35_49_5_38_52
  · fin_cases i
    · exact cover3_05_zero35_49_0_41_49
    · exact cover3_05_zero35_49_1_41_49
    · exact cover3_05_zero35_49_2_41_49
    · exact cover3_05_zero35_49_3_41_49
    · exact cover3_05_zero35_49_4_41_49
    · exact cover3_05_zero35_49_5_41_49
  · fin_cases i
    · exact cover3_05_zero35_49_0_41_56
    · exact cover3_05_zero35_49_1_41_56
    · exact cover3_05_zero35_49_2_41_56
    · exact cover3_05_zero35_49_3_41_56
    · exact cover3_05_zero35_49_4_41_56
    · exact cover3_05_zero35_49_5_41_56
  · fin_cases i
    · exact cover3_05_zero35_49_0_42_50
    · exact cover3_05_zero35_49_1_42_50
    · exact cover3_05_zero35_49_2_42_50
    · exact cover3_05_zero35_49_3_42_50
    · exact cover3_05_zero35_49_4_42_50
    · exact cover3_05_zero35_49_5_42_50
  · fin_cases i
    · exact cover3_05_zero35_49_0_42_56
    · exact cover3_05_zero35_49_1_42_56
    · exact cover3_05_zero35_49_2_42_56
    · exact cover3_05_zero35_49_3_42_56
    · exact cover3_05_zero35_49_4_42_56
    · exact cover3_05_zero35_49_5_42_56
  · fin_cases i
    · exact cover3_05_zero35_49_0_44_52
    · exact cover3_05_zero35_49_1_44_52
    · exact cover3_05_zero35_49_2_44_52
    · exact cover3_05_zero35_49_3_44_52
    · exact cover3_05_zero35_49_4_44_52
    · exact cover3_05_zero35_49_5_44_52
  · fin_cases i
    · exact cover3_05_zero35_49_0_44_56
    · exact cover3_05_zero35_49_1_44_56
    · exact cover3_05_zero35_49_2_44_56
    · exact cover3_05_zero35_49_3_44_56
    · exact cover3_05_zero35_49_4_44_56
    · exact cover3_05_zero35_49_5_44_56
  · fin_cases i
    · exact cover3_05_zero35_52_0_35_52
    · exact cover3_05_zero35_52_1_35_52
    · exact cover3_05_zero35_52_2_35_52
    · exact cover3_05_zero35_52_3_35_52
    · exact cover3_05_zero35_52_4_35_52
    · exact cover3_05_zero35_52_5_35_52
  · fin_cases i
    · exact cover3_05_zero35_52_0_35_56
    · exact cover3_05_zero35_52_1_35_56
    · exact cover3_05_zero35_52_2_35_56
    · exact cover3_05_zero35_52_3_35_56
    · exact cover3_05_zero35_52_4_35_56
    · exact cover3_05_zero35_52_5_35_56
  · fin_cases i
    · exact cover3_05_zero35_52_0_37_50
    · exact cover3_05_zero35_52_1_37_50
    · exact cover3_05_zero35_52_2_37_50
    · exact cover3_05_zero35_52_3_37_50
    · exact cover3_05_zero35_52_4_37_50
    · exact cover3_05_zero35_52_5_37_50
  · fin_cases i
    · exact cover3_05_zero35_52_0_37_56
    · exact cover3_05_zero35_52_1_37_56
    · exact cover3_05_zero35_52_2_37_56
    · exact cover3_05_zero35_52_3_37_56
    · exact cover3_05_zero35_52_4_37_56
    · exact cover3_05_zero35_52_5_37_56
  · fin_cases i
    · exact cover3_05_zero35_52_0_38_49
    · exact cover3_05_zero35_52_1_38_49
    · exact cover3_05_zero35_52_2_38_49
    · exact cover3_05_zero35_52_3_38_49
    · exact cover3_05_zero35_52_4_38_49
    · exact cover3_05_zero35_52_5_38_49
  · fin_cases i
    · exact cover3_05_zero35_52_0_38_56
    · exact cover3_05_zero35_52_1_38_56
    · exact cover3_05_zero35_52_2_38_56
    · exact cover3_05_zero35_52_3_38_56
    · exact cover3_05_zero35_52_4_38_56
    · exact cover3_05_zero35_52_5_38_56
  · fin_cases i
    · exact cover3_05_zero35_52_0_41_50
    · exact cover3_05_zero35_52_1_41_50
    · exact cover3_05_zero35_52_2_41_50
    · exact cover3_05_zero35_52_3_41_50
    · exact cover3_05_zero35_52_4_41_50
    · exact cover3_05_zero35_52_5_41_50
  · fin_cases i
    · exact cover3_05_zero35_52_0_41_52
    · exact cover3_05_zero35_52_1_41_52
    · exact cover3_05_zero35_52_2_41_52
    · exact cover3_05_zero35_52_3_41_52
    · exact cover3_05_zero35_52_4_41_52
    · exact cover3_05_zero35_52_5_41_52
  · fin_cases i
    · exact cover3_05_zero35_52_0_42_49
    · exact cover3_05_zero35_52_1_42_49
    · exact cover3_05_zero35_52_2_42_49
    · exact cover3_05_zero35_52_3_42_49
    · exact cover3_05_zero35_52_4_42_49
    · exact cover3_05_zero35_52_5_42_49
  · fin_cases i
    · exact cover3_05_zero35_52_0_42_52
    · exact cover3_05_zero35_52_1_42_52
    · exact cover3_05_zero35_52_2_42_52
    · exact cover3_05_zero35_52_3_42_52
    · exact cover3_05_zero35_52_4_42_52
    · exact cover3_05_zero35_52_5_42_52
  · fin_cases i
    · exact cover3_05_zero35_52_0_44_49
    · exact cover3_05_zero35_52_1_44_49
    · exact cover3_05_zero35_52_2_44_49
    · exact cover3_05_zero35_52_3_44_49
    · exact cover3_05_zero35_52_4_44_49
    · exact cover3_05_zero35_52_5_44_49
  · fin_cases i
    · exact cover3_05_zero35_52_0_44_50
    · exact cover3_05_zero35_52_1_44_50
    · exact cover3_05_zero35_52_2_44_50
    · exact cover3_05_zero35_52_3_44_50
    · exact cover3_05_zero35_52_4_44_50
    · exact cover3_05_zero35_52_5_44_50
  · fin_cases i
    · exact cover3_05_zero49_50_0_49_50
    · exact cover3_05_zero49_50_1_49_50
    · exact cover3_05_zero49_50_2_49_50
    · exact cover3_05_zero49_50_3_49_50
    · exact cover3_05_zero49_50_4_49_50
    · exact cover3_05_zero49_50_5_49_50
  · fin_cases i
    · exact cover3_05_zero49_50_0_49_52
    · exact cover3_05_zero49_50_1_49_52
    · exact cover3_05_zero49_50_2_49_52
    · exact cover3_05_zero49_50_3_49_52
    · exact cover3_05_zero49_50_4_49_52
    · exact cover3_05_zero49_50_5_49_52
  · fin_cases i
    · exact cover3_05_zero49_50_0_49_56
    · exact cover3_05_zero49_50_1_49_56
    · exact cover3_05_zero49_50_2_49_56
    · exact cover3_05_zero49_50_3_49_56
    · exact cover3_05_zero49_50_4_49_56
    · exact cover3_05_zero49_50_5_49_56
  · fin_cases i
    · exact cover3_05_zero49_50_0_50_52
    · exact cover3_05_zero49_50_1_50_52
    · exact cover3_05_zero49_50_2_50_52
    · exact cover3_05_zero49_50_3_50_52
    · exact cover3_05_zero49_50_4_50_52
    · exact cover3_05_zero49_50_5_50_52
  · fin_cases i
    · exact cover3_05_zero49_50_0_50_56
    · exact cover3_05_zero49_50_1_50_56
    · exact cover3_05_zero49_50_2_50_56
    · exact cover3_05_zero49_50_3_50_56
    · exact cover3_05_zero49_50_4_50_56
    · exact cover3_05_zero49_50_5_50_56
  · fin_cases i
    · exact cover3_05_zero49_50_0_52_56
    · exact cover3_05_zero49_50_1_52_56
    · exact cover3_05_zero49_50_2_52_56
    · exact cover3_05_zero49_50_3_52_56
    · exact cover3_05_zero49_50_4_52_56
    · exact cover3_05_zero49_50_5_52_56

/-- At the two vectors with four equal leading entries the same placements suffice. -/
def Cnt.FourPairs (ts : List ℕ) : Prop :=
  Cnt.TopPairs ts ∨ Cnt.LowerPairs0 ts ∨ Cnt.LowerPairs1 ts ∨ Cnt.LowerPairs2 ts

/-- Additional distinct pairs in either order. -/
def Cnt.Moved37 (v ts : List ℕ) : Prop :=
  ∃ us : List ℕ, us.Perm ts ∧
    ((v = [4,4,3,3,3,2] ∧ Cnt.Moved443332 us) ∨
     ((v = [4,4,4,4,2,1] ∨ v = [4,4,4,4,3,0]) ∧ Cnt.FourPairs us))

theorem Cnt.Moved37.group {v ts : List ℕ} (h : Cnt.Moved37 v ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) v ts := by
  obtain ⟨us, p, hm⟩ := h
  apply Cnt.Group.perm _ p
  rcases hm with ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩
  · exact h.group i
  · rcases h with h | h | h | h <;> exact h.group421 i
  · rcases h with h | h | h | h <;> exact h.group430 i

end Erdos151
