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

def Cnt.Moved444421 (ts : List ℕ) : Prop :=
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

theorem Cnt.Moved444421.group {ts : List ℕ} (h : Cnt.Moved444421 ts) (i : Fin 6) :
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

def Cnt.Moved444430 (ts : List ℕ) : Prop :=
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

theorem Cnt.Moved444430.group {ts : List ℕ} (h : Cnt.Moved444430 ts) (i : Fin 6) :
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

/-- Distinct pairs transported from mask 7 by permutations fixing the private sizes. -/
def Cnt.Moved37 (v ts : List ℕ) : Prop :=
  ∃ us : List ℕ, us.Perm ts ∧
    ((v = [4,4,3,3,3,2] ∧ Cnt.Moved443332 ts) ∨
     (v = [4,4,4,4,2,1] ∧ Cnt.Moved444421 ts) ∨
     (v = [4,4,4,4,3,0] ∧ Cnt.Moved444430 ts))

theorem Cnt.Moved37.group {v ts : List ℕ} (h : Cnt.Moved37 v ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) v ts := by
  obtain ⟨us, p, hm⟩ := h
  apply Cnt.Group.perm _ p
  rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h.group i

end Erdos151
