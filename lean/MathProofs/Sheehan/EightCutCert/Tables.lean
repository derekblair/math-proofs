import MathProofs.Sheehan.EightCutCert.RupKernel

/-!
# Finite Tables, 8-Dimensional Row Code, and 2-Stage `S_8`-Orbit Collapse (`EightCutCert.Tables`)

Pure Lean-core finite tables and kernel-checked identities (`rfl`, zero `native_decide`,
zero `set_option` overrides, zero axioms) for the 105 perfect matchings of `Fin 8`, the
28 unordered pairs, the 70 four-element blocks, the 8-dimensional GF(2) row space of the
matching-connectivity matrix `H`, the 2-stage `S_8`-orbit collapse into 13 canonical orbits,
and the structured original-clause generator `origClause`.
-/

namespace Sheehan
namespace EightCutCert

/-! ### 1. Basic tables: 28 pairs, 70 four-blocks, 105 matchings -/

def get2 {α : Type} (t : Oct2 α) (i : Nat) : α :=
  (t.get (i / 8)).get (i % 8)

private def pair28Tbl_0_0 : Oct (Nat × Nat) := .mk (0, 1) (0, 2) (0, 3) (0, 4) (0, 5) (0, 6) (0, 7) (1, 2)
private def pair28Tbl_0_1 : Oct (Nat × Nat) := .mk (1, 3) (1, 4) (1, 5) (1, 6) (1, 7) (2, 3) (2, 4) (2, 5)
private def pair28Tbl_0_2 : Oct (Nat × Nat) := .mk (2, 6) (2, 7) (3, 4) (3, 5) (3, 6) (3, 7) (4, 5) (4, 6)
private def pair28Tbl_0_3 : Oct (Nat × Nat) := .mk (4, 7) (5, 6) (5, 7) (6, 7) (0, 1) (0, 1) (0, 1) (0, 1)
private def pair28Tbl_0_4 : Oct (Nat × Nat) := .mk (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1)
private def pair28Tbl_0_5 : Oct (Nat × Nat) := .mk (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1)
private def pair28Tbl_0_6 : Oct (Nat × Nat) := .mk (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1)
private def pair28Tbl_0_7 : Oct (Nat × Nat) := .mk (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1)
def pair28Tbl : Oct2 (Nat × Nat) := .mk pair28Tbl_0_0 pair28Tbl_0_1 pair28Tbl_0_2 pair28Tbl_0_3 pair28Tbl_0_4 pair28Tbl_0_5 pair28Tbl_0_6 pair28Tbl_0_7

def pair28 (e : Nat) : Nat × Nat := get2 pair28Tbl e

private def block70Tbl_0_0 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 1, 2, 3) (0, 1, 2, 4) (0, 1, 2, 5) (0, 1, 2, 6) (0, 1, 2, 7) (0, 1, 3, 4) (0, 1, 3, 5) (0, 1, 3, 6)
private def block70Tbl_0_1 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 1, 3, 7) (0, 1, 4, 5) (0, 1, 4, 6) (0, 1, 4, 7) (0, 1, 5, 6) (0, 1, 5, 7) (0, 1, 6, 7) (0, 2, 3, 4)
private def block70Tbl_0_2 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 2, 3, 5) (0, 2, 3, 6) (0, 2, 3, 7) (0, 2, 4, 5) (0, 2, 4, 6) (0, 2, 4, 7) (0, 2, 5, 6) (0, 2, 5, 7)
private def block70Tbl_0_3 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 2, 6, 7) (0, 3, 4, 5) (0, 3, 4, 6) (0, 3, 4, 7) (0, 3, 5, 6) (0, 3, 5, 7) (0, 3, 6, 7) (0, 4, 5, 6)
private def block70Tbl_0_4 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 4, 5, 7) (0, 4, 6, 7) (0, 5, 6, 7) (1, 2, 3, 4) (1, 2, 3, 5) (1, 2, 3, 6) (1, 2, 3, 7) (1, 2, 4, 5)
private def block70Tbl_0_5 : Oct (Nat × Nat × Nat × Nat) := .mk (1, 2, 4, 6) (1, 2, 4, 7) (1, 2, 5, 6) (1, 2, 5, 7) (1, 2, 6, 7) (1, 3, 4, 5) (1, 3, 4, 6) (1, 3, 4, 7)
private def block70Tbl_0_6 : Oct (Nat × Nat × Nat × Nat) := .mk (1, 3, 5, 6) (1, 3, 5, 7) (1, 3, 6, 7) (1, 4, 5, 6) (1, 4, 5, 7) (1, 4, 6, 7) (1, 5, 6, 7) (2, 3, 4, 5)
private def block70Tbl_0_7 : Oct (Nat × Nat × Nat × Nat) := .mk (2, 3, 4, 6) (2, 3, 4, 7) (2, 3, 5, 6) (2, 3, 5, 7) (2, 3, 6, 7) (2, 4, 5, 6) (2, 4, 5, 7) (2, 4, 6, 7)
private def block70Tbl_0_8 : Oct (Nat × Nat × Nat × Nat) := .mk (2, 5, 6, 7) (3, 4, 5, 6) (3, 4, 5, 7) (3, 4, 6, 7) (3, 5, 6, 7) (4, 5, 6, 7) (0, 1, 2, 3) (0, 1, 2, 3)
private def block70Tbl_d1 : Oct (Nat × Nat × Nat × Nat) := emptyOct ((0, 1, 2, 3))
private def block70Tbl_d2 : Oct2 (Nat × Nat × Nat × Nat) := emptyOct block70Tbl_d1
private def block70Tbl_1_0 : Oct2 (Nat × Nat × Nat × Nat) := .mk block70Tbl_0_0 block70Tbl_0_1 block70Tbl_0_2 block70Tbl_0_3 block70Tbl_0_4 block70Tbl_0_5 block70Tbl_0_6 block70Tbl_0_7
private def block70Tbl_1_1 : Oct2 (Nat × Nat × Nat × Nat) := .mk block70Tbl_0_8 block70Tbl_d1 block70Tbl_d1 block70Tbl_d1 block70Tbl_d1 block70Tbl_d1 block70Tbl_d1 block70Tbl_d1
def block70Tbl : Oct3 (Nat × Nat × Nat × Nat) := .mk block70Tbl_1_0 block70Tbl_1_1 block70Tbl_d2 block70Tbl_d2 block70Tbl_d2 block70Tbl_d2 block70Tbl_d2 block70Tbl_d2

def block70 (b : Nat) : Nat × Nat × Nat × Nat := get3 block70Tbl b

private def matchMateTbl_0_0 : Oct (Oct Nat) := .mk (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 6 7 4 5) (.mk 1 0 3 2 7 6 5 4) (.mk 1 0 4 5 2 3 7 6) (.mk 1 0 4 6 2 7 3 5) (.mk 1 0 4 7 2 6 5 3) (.mk 1 0 5 4 3 2 7 6) (.mk 1 0 5 6 7 2 3 4)
private def matchMateTbl_0_1 : Oct (Oct Nat) := .mk (.mk 1 0 5 7 6 2 4 3) (.mk 1 0 6 4 3 7 2 5) (.mk 1 0 6 5 7 3 2 4) (.mk 1 0 6 7 5 4 2 3) (.mk 1 0 7 4 3 6 5 2) (.mk 1 0 7 5 6 3 4 2) (.mk 1 0 7 6 5 4 3 2) (.mk 2 3 0 1 5 4 7 6)
private def matchMateTbl_0_2 : Oct (Oct Nat) := .mk (.mk 2 3 0 1 6 7 4 5) (.mk 2 3 0 1 7 6 5 4) (.mk 2 4 0 5 1 3 7 6) (.mk 2 4 0 6 1 7 3 5) (.mk 2 4 0 7 1 6 5 3) (.mk 2 5 0 4 3 1 7 6) (.mk 2 5 0 6 7 1 3 4) (.mk 2 5 0 7 6 1 4 3)
private def matchMateTbl_0_3 : Oct (Oct Nat) := .mk (.mk 2 6 0 4 3 7 1 5) (.mk 2 6 0 5 7 3 1 4) (.mk 2 6 0 7 5 4 1 3) (.mk 2 7 0 4 3 6 5 1) (.mk 2 7 0 5 6 3 4 1) (.mk 2 7 0 6 5 4 3 1) (.mk 3 2 1 0 5 4 7 6) (.mk 3 2 1 0 6 7 4 5)
private def matchMateTbl_0_4 : Oct (Oct Nat) := .mk (.mk 3 2 1 0 7 6 5 4) (.mk 3 4 5 0 1 2 7 6) (.mk 3 4 6 0 1 7 2 5) (.mk 3 4 7 0 1 6 5 2) (.mk 3 5 4 0 2 1 7 6) (.mk 3 5 6 0 7 1 2 4) (.mk 3 5 7 0 6 1 4 2) (.mk 3 6 4 0 2 7 1 5)
private def matchMateTbl_0_5 : Oct (Oct Nat) := .mk (.mk 3 6 5 0 7 2 1 4) (.mk 3 6 7 0 5 4 1 2) (.mk 3 7 4 0 2 6 5 1) (.mk 3 7 5 0 6 2 4 1) (.mk 3 7 6 0 5 4 2 1) (.mk 4 2 1 5 0 3 7 6) (.mk 4 2 1 6 0 7 3 5) (.mk 4 2 1 7 0 6 5 3)
private def matchMateTbl_0_6 : Oct (Oct Nat) := .mk (.mk 4 3 5 1 0 2 7 6) (.mk 4 3 6 1 0 7 2 5) (.mk 4 3 7 1 0 6 5 2) (.mk 4 5 3 2 0 1 7 6) (.mk 4 5 6 7 0 1 2 3) (.mk 4 5 7 6 0 1 3 2) (.mk 4 6 3 2 0 7 1 5) (.mk 4 6 5 7 0 2 1 3)
private def matchMateTbl_0_7 : Oct (Oct Nat) := .mk (.mk 4 6 7 5 0 3 1 2) (.mk 4 7 3 2 0 6 5 1) (.mk 4 7 5 6 0 2 3 1) (.mk 4 7 6 5 0 3 2 1) (.mk 5 2 1 4 3 0 7 6) (.mk 5 2 1 6 7 0 3 4) (.mk 5 2 1 7 6 0 4 3) (.mk 5 3 4 1 2 0 7 6)
private def matchMateTbl_0_8 : Oct (Oct Nat) := .mk (.mk 5 3 6 1 7 0 2 4) (.mk 5 3 7 1 6 0 4 2) (.mk 5 4 3 2 1 0 7 6) (.mk 5 4 6 7 1 0 2 3) (.mk 5 4 7 6 1 0 3 2) (.mk 5 6 3 2 7 0 1 4) (.mk 5 6 4 7 2 0 1 3) (.mk 5 6 7 4 3 0 1 2)
private def matchMateTbl_0_9 : Oct (Oct Nat) := .mk (.mk 5 7 3 2 6 0 4 1) (.mk 5 7 4 6 2 0 3 1) (.mk 5 7 6 4 3 0 2 1) (.mk 6 2 1 4 3 7 0 5) (.mk 6 2 1 5 7 3 0 4) (.mk 6 2 1 7 5 4 0 3) (.mk 6 3 4 1 2 7 0 5) (.mk 6 3 5 1 7 2 0 4)
private def matchMateTbl_0_10 : Oct (Oct Nat) := .mk (.mk 6 3 7 1 5 4 0 2) (.mk 6 4 3 2 1 7 0 5) (.mk 6 4 5 7 1 2 0 3) (.mk 6 4 7 5 1 3 0 2) (.mk 6 5 3 2 7 1 0 4) (.mk 6 5 4 7 2 1 0 3) (.mk 6 5 7 4 3 1 0 2) (.mk 6 7 3 2 5 4 0 1)
private def matchMateTbl_0_11 : Oct (Oct Nat) := .mk (.mk 6 7 4 5 2 3 0 1) (.mk 6 7 5 4 3 2 0 1) (.mk 7 2 1 4 3 6 5 0) (.mk 7 2 1 5 6 3 4 0) (.mk 7 2 1 6 5 4 3 0) (.mk 7 3 4 1 2 6 5 0) (.mk 7 3 5 1 6 2 4 0) (.mk 7 3 6 1 5 4 2 0)
private def matchMateTbl_0_12 : Oct (Oct Nat) := .mk (.mk 7 4 3 2 1 6 5 0) (.mk 7 4 5 6 1 2 3 0) (.mk 7 4 6 5 1 3 2 0) (.mk 7 5 3 2 6 1 4 0) (.mk 7 5 4 6 2 1 3 0) (.mk 7 5 6 4 3 1 2 0) (.mk 7 6 3 2 5 4 1 0) (.mk 7 6 4 5 2 3 1 0)
private def matchMateTbl_0_13 : Oct (Oct Nat) := .mk (.mk 7 6 5 4 3 2 1 0) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6) (.mk 1 0 3 2 5 4 7 6)
private def matchMateTbl_d1 : Oct (Oct Nat) := emptyOct ((.mk 1 0 3 2 5 4 7 6))
private def matchMateTbl_d2 : Oct2 (Oct Nat) := emptyOct matchMateTbl_d1
private def matchMateTbl_1_0 : Oct2 (Oct Nat) := .mk matchMateTbl_0_0 matchMateTbl_0_1 matchMateTbl_0_2 matchMateTbl_0_3 matchMateTbl_0_4 matchMateTbl_0_5 matchMateTbl_0_6 matchMateTbl_0_7
private def matchMateTbl_1_1 : Oct2 (Oct Nat) := .mk matchMateTbl_0_8 matchMateTbl_0_9 matchMateTbl_0_10 matchMateTbl_0_11 matchMateTbl_0_12 matchMateTbl_0_13 matchMateTbl_d1 matchMateTbl_d1
def matchMateTbl : Oct3 (Oct Nat) := .mk matchMateTbl_1_0 matchMateTbl_1_1 matchMateTbl_d2 matchMateTbl_d2 matchMateTbl_d2 matchMateTbl_d2 matchMateTbl_d2 matchMateTbl_d2

def matchMate (i : Nat) (x : Nat) : Nat := (get3 matchMateTbl i).get x

private def matchEdgesTbl_0_0 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 13, 22, 27) (0, 13, 23, 26) (0, 13, 24, 25) (0, 14, 19, 27) (0, 14, 20, 26) (0, 14, 21, 25) (0, 15, 18, 27) (0, 15, 20, 24)
private def matchEdgesTbl_0_1 : Oct (Nat × Nat × Nat × Nat) := .mk (0, 15, 21, 23) (0, 16, 18, 26) (0, 16, 19, 24) (0, 16, 21, 22) (0, 17, 18, 25) (0, 17, 19, 23) (0, 17, 20, 22) (1, 8, 22, 27)
private def matchEdgesTbl_0_2 : Oct (Nat × Nat × Nat × Nat) := .mk (1, 8, 23, 26) (1, 8, 24, 25) (1, 9, 19, 27) (1, 9, 20, 26) (1, 9, 21, 25) (1, 10, 18, 27) (1, 10, 20, 24) (1, 10, 21, 23)
private def matchEdgesTbl_0_3 : Oct (Nat × Nat × Nat × Nat) := .mk (1, 11, 18, 26) (1, 11, 19, 24) (1, 11, 21, 22) (1, 12, 18, 25) (1, 12, 19, 23) (1, 12, 20, 22) (2, 7, 22, 27) (2, 7, 23, 26)
private def matchEdgesTbl_0_4 : Oct (Nat × Nat × Nat × Nat) := .mk (2, 7, 24, 25) (2, 9, 15, 27) (2, 9, 16, 26) (2, 9, 17, 25) (2, 10, 14, 27) (2, 10, 16, 24) (2, 10, 17, 23) (2, 11, 14, 26)
private def matchEdgesTbl_0_5 : Oct (Nat × Nat × Nat × Nat) := .mk (2, 11, 15, 24) (2, 11, 17, 22) (2, 12, 14, 25) (2, 12, 15, 23) (2, 12, 16, 22) (3, 7, 19, 27) (3, 7, 20, 26) (3, 7, 21, 25)
private def matchEdgesTbl_0_6 : Oct (Nat × Nat × Nat × Nat) := .mk (3, 8, 15, 27) (3, 8, 16, 26) (3, 8, 17, 25) (3, 10, 13, 27) (3, 10, 16, 21) (3, 10, 17, 20) (3, 11, 13, 26) (3, 11, 15, 21)
private def matchEdgesTbl_0_7 : Oct (Nat × Nat × Nat × Nat) := .mk (3, 11, 17, 19) (3, 12, 13, 25) (3, 12, 15, 20) (3, 12, 16, 19) (4, 7, 18, 27) (4, 7, 20, 24) (4, 7, 21, 23) (4, 8, 14, 27)
private def matchEdgesTbl_0_8 : Oct (Nat × Nat × Nat × Nat) := .mk (4, 8, 16, 24) (4, 8, 17, 23) (4, 9, 13, 27) (4, 9, 16, 21) (4, 9, 17, 20) (4, 11, 13, 24) (4, 11, 14, 21) (4, 11, 17, 18)
private def matchEdgesTbl_0_9 : Oct (Nat × Nat × Nat × Nat) := .mk (4, 12, 13, 23) (4, 12, 14, 20) (4, 12, 16, 18) (5, 7, 18, 26) (5, 7, 19, 24) (5, 7, 21, 22) (5, 8, 14, 26) (5, 8, 15, 24)
private def matchEdgesTbl_0_10 : Oct (Nat × Nat × Nat × Nat) := .mk (5, 8, 17, 22) (5, 9, 13, 26) (5, 9, 15, 21) (5, 9, 17, 19) (5, 10, 13, 24) (5, 10, 14, 21) (5, 10, 17, 18) (5, 12, 13, 22)
private def matchEdgesTbl_0_11 : Oct (Nat × Nat × Nat × Nat) := .mk (5, 12, 14, 19) (5, 12, 15, 18) (6, 7, 18, 25) (6, 7, 19, 23) (6, 7, 20, 22) (6, 8, 14, 25) (6, 8, 15, 23) (6, 8, 16, 22)
private def matchEdgesTbl_0_12 : Oct (Nat × Nat × Nat × Nat) := .mk (6, 9, 13, 25) (6, 9, 15, 20) (6, 9, 16, 19) (6, 10, 13, 23) (6, 10, 14, 20) (6, 10, 16, 18) (6, 11, 13, 22) (6, 11, 14, 19)
private def matchEdgesTbl_0_13 : Oct (Nat × Nat × Nat × Nat) := .mk (6, 11, 15, 18) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0)
private def matchEdgesTbl_d1 : Oct (Nat × Nat × Nat × Nat) := emptyOct ((0, 0, 0, 0))
private def matchEdgesTbl_d2 : Oct2 (Nat × Nat × Nat × Nat) := emptyOct matchEdgesTbl_d1
private def matchEdgesTbl_1_0 : Oct2 (Nat × Nat × Nat × Nat) := .mk matchEdgesTbl_0_0 matchEdgesTbl_0_1 matchEdgesTbl_0_2 matchEdgesTbl_0_3 matchEdgesTbl_0_4 matchEdgesTbl_0_5 matchEdgesTbl_0_6 matchEdgesTbl_0_7
private def matchEdgesTbl_1_1 : Oct2 (Nat × Nat × Nat × Nat) := .mk matchEdgesTbl_0_8 matchEdgesTbl_0_9 matchEdgesTbl_0_10 matchEdgesTbl_0_11 matchEdgesTbl_0_12 matchEdgesTbl_0_13 matchEdgesTbl_d1 matchEdgesTbl_d1
def matchEdgesTbl : Oct3 (Nat × Nat × Nat × Nat) := .mk matchEdgesTbl_1_0 matchEdgesTbl_1_1 matchEdgesTbl_d2 matchEdgesTbl_d2 matchEdgesTbl_d2 matchEdgesTbl_d2 matchEdgesTbl_d2 matchEdgesTbl_d2

def matchEdges (i : Nat) : Nat × Nat × Nat × Nat := get3 matchEdgesTbl i

private def matchSplitsTbl_0_0 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((0, 0, 69, 0), (9, 0, 60, 0), (14, 0, 55, 0)) ((0, 0, 69, 1), (10, 0, 59, 0), (13, 0, 56, 0)) ((0, 0, 69, 2), (11, 0, 58, 0), (12, 0, 57, 0)) ((1, 0, 68, 0), (6, 0, 63, 0), (14, 0, 55, 1)) ((1, 0, 68, 1), (7, 0, 62, 0), (13, 0, 56, 1)) ((1, 0, 68, 2), (8, 0, 61, 0), (12, 0, 57, 1)) ((2, 0, 67, 0), (5, 0, 64, 0), (14, 0, 55, 2)) ((2, 0, 67, 1), (7, 0, 62, 1), (11, 0, 58, 1))
private def matchSplitsTbl_0_1 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((2, 0, 67, 2), (8, 0, 61, 1), (10, 0, 59, 1)) ((3, 0, 66, 0), (5, 0, 64, 1), (13, 0, 56, 2)) ((3, 0, 66, 1), (6, 0, 63, 1), (11, 0, 58, 2)) ((3, 0, 66, 2), (8, 0, 61, 2), (9, 0, 60, 1)) ((4, 0, 65, 0), (5, 0, 64, 2), (12, 0, 57, 2)) ((4, 0, 65, 1), (6, 0, 63, 2), (10, 0, 59, 2)) ((4, 0, 65, 2), (7, 0, 62, 2), (9, 0, 60, 2)) ((0, 1, 69, 0), (19, 0, 50, 0), (24, 0, 45, 0))
private def matchSplitsTbl_0_2 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((0, 1, 69, 1), (20, 0, 49, 0), (23, 0, 46, 0)) ((0, 1, 69, 2), (21, 0, 48, 0), (22, 0, 47, 0)) ((1, 1, 68, 0), (16, 0, 53, 0), (24, 0, 45, 1)) ((1, 1, 68, 1), (17, 0, 52, 0), (23, 0, 46, 1)) ((1, 1, 68, 2), (18, 0, 51, 0), (22, 0, 47, 1)) ((2, 1, 67, 0), (15, 0, 54, 0), (24, 0, 45, 2)) ((2, 1, 67, 1), (17, 0, 52, 1), (21, 0, 48, 1)) ((2, 1, 67, 2), (18, 0, 51, 1), (20, 0, 49, 1))
private def matchSplitsTbl_0_3 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((3, 1, 66, 0), (15, 0, 54, 1), (23, 0, 46, 2)) ((3, 1, 66, 1), (16, 0, 53, 1), (21, 0, 48, 2)) ((3, 1, 66, 2), (18, 0, 51, 2), (19, 0, 50, 1)) ((4, 1, 65, 0), (15, 0, 54, 2), (22, 0, 47, 2)) ((4, 1, 65, 1), (16, 0, 53, 2), (20, 0, 49, 2)) ((4, 1, 65, 2), (17, 0, 52, 2), (19, 0, 50, 2)) ((0, 2, 69, 0), (25, 0, 44, 0), (30, 0, 39, 0)) ((0, 2, 69, 1), (26, 0, 43, 0), (29, 0, 40, 0))
private def matchSplitsTbl_0_4 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((0, 2, 69, 2), (27, 0, 42, 0), (28, 0, 41, 0)) ((5, 1, 64, 0), (16, 1, 53, 0), (30, 0, 39, 1)) ((5, 1, 64, 1), (17, 1, 52, 0), (29, 0, 40, 1)) ((5, 1, 64, 2), (18, 1, 51, 0), (28, 0, 41, 1)) ((6, 1, 63, 0), (15, 1, 54, 0), (30, 0, 39, 2)) ((6, 1, 63, 1), (17, 1, 52, 1), (27, 0, 42, 1)) ((6, 1, 63, 2), (18, 1, 51, 1), (26, 0, 43, 1)) ((7, 1, 62, 0), (15, 1, 54, 1), (29, 0, 40, 2))
private def matchSplitsTbl_0_5 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((7, 1, 62, 1), (16, 1, 53, 1), (27, 0, 42, 2)) ((7, 1, 62, 2), (18, 1, 51, 2), (25, 0, 44, 1)) ((8, 1, 61, 0), (15, 1, 54, 2), (28, 0, 41, 2)) ((8, 1, 61, 1), (16, 1, 53, 2), (26, 0, 43, 2)) ((8, 1, 61, 2), (17, 1, 52, 2), (25, 0, 44, 2)) ((1, 2, 68, 0), (25, 1, 44, 0), (33, 0, 36, 0)) ((1, 2, 68, 1), (26, 1, 43, 0), (32, 0, 37, 0)) ((1, 2, 68, 2), (27, 1, 42, 0), (31, 0, 38, 0))
private def matchSplitsTbl_0_6 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((5, 2, 64, 0), (19, 1, 50, 0), (33, 0, 36, 1)) ((5, 2, 64, 1), (20, 1, 49, 0), (32, 0, 37, 1)) ((5, 2, 64, 2), (21, 1, 48, 0), (31, 0, 38, 1)) ((9, 1, 60, 0), (15, 2, 54, 0), (33, 0, 36, 2)) ((9, 1, 60, 1), (20, 1, 49, 1), (27, 1, 42, 1)) ((9, 1, 60, 2), (21, 1, 48, 1), (26, 1, 43, 1)) ((10, 1, 59, 0), (15, 2, 54, 1), (32, 0, 37, 2)) ((10, 1, 59, 1), (19, 1, 50, 1), (27, 1, 42, 2))
private def matchSplitsTbl_0_7 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((10, 1, 59, 2), (21, 1, 48, 2), (25, 1, 44, 1)) ((11, 1, 58, 0), (15, 2, 54, 2), (31, 0, 38, 2)) ((11, 1, 58, 1), (19, 1, 50, 2), (26, 1, 43, 2)) ((11, 1, 58, 2), (20, 1, 49, 2), (25, 1, 44, 2)) ((2, 2, 67, 0), (25, 2, 44, 0), (34, 0, 35, 0)) ((2, 2, 67, 1), (28, 1, 41, 0), (32, 1, 37, 0)) ((2, 2, 67, 2), (29, 1, 40, 0), (31, 1, 38, 0)) ((6, 2, 63, 0), (19, 2, 50, 0), (34, 0, 35, 1))
private def matchSplitsTbl_0_8 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((6, 2, 63, 1), (22, 1, 47, 0), (32, 1, 37, 1)) ((6, 2, 63, 2), (23, 1, 46, 0), (31, 1, 38, 1)) ((9, 2, 60, 0), (16, 2, 53, 0), (34, 0, 35, 2)) ((9, 2, 60, 1), (22, 1, 47, 1), (29, 1, 40, 1)) ((9, 2, 60, 2), (23, 1, 46, 1), (28, 1, 41, 1)) ((12, 1, 57, 0), (16, 2, 53, 1), (32, 1, 37, 2)) ((12, 1, 57, 1), (19, 2, 50, 1), (29, 1, 40, 2)) ((12, 1, 57, 2), (23, 1, 46, 2), (25, 2, 44, 1))
private def matchSplitsTbl_0_9 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((13, 1, 56, 0), (16, 2, 53, 2), (31, 1, 38, 2)) ((13, 1, 56, 1), (19, 2, 50, 2), (28, 1, 41, 2)) ((13, 1, 56, 2), (22, 1, 47, 2), (25, 2, 44, 2)) ((3, 2, 66, 0), (26, 2, 43, 0), (34, 1, 35, 0)) ((3, 2, 66, 1), (28, 2, 41, 0), (33, 1, 36, 0)) ((3, 2, 66, 2), (30, 1, 39, 0), (31, 2, 38, 0)) ((7, 2, 62, 0), (20, 2, 49, 0), (34, 1, 35, 1)) ((7, 2, 62, 1), (22, 2, 47, 0), (33, 1, 36, 1))
private def matchSplitsTbl_0_10 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((7, 2, 62, 2), (24, 1, 45, 0), (31, 2, 38, 1)) ((10, 2, 59, 0), (17, 2, 52, 0), (34, 1, 35, 2)) ((10, 2, 59, 1), (22, 2, 47, 1), (30, 1, 39, 1)) ((10, 2, 59, 2), (24, 1, 45, 1), (28, 2, 41, 1)) ((12, 2, 57, 0), (17, 2, 52, 1), (33, 1, 36, 2)) ((12, 2, 57, 1), (20, 2, 49, 1), (30, 1, 39, 2)) ((12, 2, 57, 2), (24, 1, 45, 2), (26, 2, 43, 1)) ((14, 1, 55, 0), (17, 2, 52, 2), (31, 2, 38, 2))
private def matchSplitsTbl_0_11 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((14, 1, 55, 1), (20, 2, 49, 2), (28, 2, 41, 2)) ((14, 1, 55, 2), (22, 2, 47, 2), (26, 2, 43, 2)) ((4, 2, 65, 0), (27, 2, 42, 0), (34, 2, 35, 0)) ((4, 2, 65, 1), (29, 2, 40, 0), (33, 2, 36, 0)) ((4, 2, 65, 2), (30, 2, 39, 0), (32, 2, 37, 0)) ((8, 2, 61, 0), (21, 2, 48, 0), (34, 2, 35, 1)) ((8, 2, 61, 1), (23, 2, 46, 0), (33, 2, 36, 1)) ((8, 2, 61, 2), (24, 2, 45, 0), (32, 2, 37, 1))
private def matchSplitsTbl_0_12 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((11, 2, 58, 0), (18, 2, 51, 0), (34, 2, 35, 2)) ((11, 2, 58, 1), (23, 2, 46, 1), (30, 2, 39, 1)) ((11, 2, 58, 2), (24, 2, 45, 1), (29, 2, 40, 1)) ((13, 2, 56, 0), (18, 2, 51, 1), (33, 2, 36, 2)) ((13, 2, 56, 1), (21, 2, 48, 1), (30, 2, 39, 2)) ((13, 2, 56, 2), (24, 2, 45, 2), (27, 2, 42, 1)) ((14, 2, 55, 0), (18, 2, 51, 2), (32, 2, 37, 2)) ((14, 2, 55, 1), (21, 2, 48, 2), (29, 2, 40, 2))
private def matchSplitsTbl_0_13 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk ((14, 2, 55, 2), (23, 2, 46, 2), (27, 2, 42, 2)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)) ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
private def matchSplitsTbl_d1 : Oct ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := emptyOct (((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)))
private def matchSplitsTbl_d2 : Oct2 ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := emptyOct matchSplitsTbl_d1
private def matchSplitsTbl_1_0 : Oct2 ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk matchSplitsTbl_0_0 matchSplitsTbl_0_1 matchSplitsTbl_0_2 matchSplitsTbl_0_3 matchSplitsTbl_0_4 matchSplitsTbl_0_5 matchSplitsTbl_0_6 matchSplitsTbl_0_7
private def matchSplitsTbl_1_1 : Oct2 ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk matchSplitsTbl_0_8 matchSplitsTbl_0_9 matchSplitsTbl_0_10 matchSplitsTbl_0_11 matchSplitsTbl_0_12 matchSplitsTbl_0_13 matchSplitsTbl_d1 matchSplitsTbl_d1
def matchSplitsTbl : Oct3 ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := .mk matchSplitsTbl_1_0 matchSplitsTbl_1_1 matchSplitsTbl_d2 matchSplitsTbl_d2 matchSplitsTbl_d2 matchSplitsTbl_d2 matchSplitsTbl_d2 matchSplitsTbl_d2

def matchSplits (i : Nat) :
    (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  get3 matchSplitsTbl i

/-- Exact canonical lexicographic index `0..104` of any fixed-point-free involution `f` on `0..7`
using zero list allocations. -/
def encodeMate (f : Nat → Nat) : Nat :=
  let k0 := f 0
  let r0 := k0 - 1
  let a1 := if k0 == 1 then 2 else 1
  let k1 := f a1
  -- rank of k1 among remaining elements after a1 (k1 > a1 since a1 is min remaining)
  let r1 := (k1 - a1 - 1) - (if a1 < k0 && k0 < k1 then 1 else 0)
  let a2 :=
    if a1 != 1 && k0 != 1 && k1 != 1 then 1
    else if a1 != 2 && k0 != 2 && k1 != 2 then 2
    else if a1 != 3 && k0 != 3 && k1 != 3 then 3
    else if a1 != 4 && k0 != 4 && k1 != 4 then 4
    else 5
  let k2 := f a2
  let r2 := (k2 - a2 - 1)
    - (if a2 < k0 && k0 < k2 then 1 else 0)
    - (if a2 < a1 && a1 < k2 then 1 else 0)
    - (if a2 < k1 && k1 < k2 then 1 else 0)
  r0 * 15 + r1 * 3 + r2

def hConnMates (m1 m2 : Oct Nat) : Bool :=
  match m1, m2 with
  | m1@(.mk _ _ _ _ _ _ _ _), m2@(.mk _ _ _ _ _ _ _ _) =>
    match m2.get (m1.get 0) with
    | 0 => false
    | v1 =>
      match m2.get (m1.get v1) with
      | 0 => false
      | v2 =>
        match m2.get (m1.get v2) with
        | 0 => false
        | v3 => m2.get (m1.get v3) == 0

def hConn (i j : Nat) : Bool :=
  hConnMates (get3 matchMateTbl i) (get3 matchMateTbl j)

def isBijective8Pair (p q : Oct Nat) : Bool :=
  let ok (i : Nat) : Bool :=
    p.get i < 8 && q.get i < 8 && p.get (q.get i) == i && q.get (p.get i) == i
  ok 0 && ok 1 && ok 2 && ok 3 && ok 4 && ok 5 && ok 6 && ok 7

def permMatchAux (p q : Oct Nat) (i : Nat) : Nat :=
  let m := get3 matchMateTbl i
  encodeMate (fun x => p.get (m.get (q.get x)))

/-! ### 2. Eight-dimensional GF(2) row space of `H` -/

def piv8 (k : Nat) : Nat :=
  match k with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
  | 4 => 15 | 5 => 16 | 6 => 18 | _ => 19

private def coeff105Tbl_0_0 : Oct (Nat) := .mk 1 2 3 4 8 12 5 14
private def coeff105Tbl_0_1 : Oct (Nat) := .mk 11 10 13 7 15 9 6 16
private def coeff105Tbl_0_2 : Oct (Nat) := .mk 32 48 64 128 192 80 224 176
private def coeff105Tbl_0_3 : Oct (Nat) := .mk 160 208 112 240 144 96 17 34
private def coeff105Tbl_0_4 : Oct (Nat) := .mk 51 84 168 252 69 222 155 138
private def coeff105Tbl_0_5 : Oct (Nat) := .mk 237 103 207 185 118 68 136 204
private def coeff105Tbl_0_6 : Oct (Nat) := .mk 81 162 243 21 123 110 42 183
private def coeff105Tbl_0_7 : Oct (Nat) := .mk 157 63 230 217 85 238 187 65
private def coeff105Tbl_0_8 : Oct (Nat) := .mk 211 146 20 124 104 61 199 250
private def coeff105Tbl_0_9 : Oct (Nat) := .mk 41 134 175 170 221 119 130 227
private def coeff105Tbl_0_10 : Oct (Nat) := .mk 97 40 188 148 62 203 245 22
private def coeff105Tbl_0_11 : Oct (Nat) := .mk 73 95 255 153 102 195 178 113
private def coeff105Tbl_0_12 : Oct (Nat) := .mk 60 232 212 43 142 165 23 77
private def coeff105Tbl_0_13 : Oct (Nat) := .mk 90 0 0 0 0 0 0 0
private def coeff105Tbl_d1 : Oct (Nat) := emptyOct (0)
private def coeff105Tbl_d2 : Oct2 (Nat) := emptyOct coeff105Tbl_d1
private def coeff105Tbl_1_0 : Oct2 (Nat) := .mk coeff105Tbl_0_0 coeff105Tbl_0_1 coeff105Tbl_0_2 coeff105Tbl_0_3 coeff105Tbl_0_4 coeff105Tbl_0_5 coeff105Tbl_0_6 coeff105Tbl_0_7
private def coeff105Tbl_1_1 : Oct2 (Nat) := .mk coeff105Tbl_0_8 coeff105Tbl_0_9 coeff105Tbl_0_10 coeff105Tbl_0_11 coeff105Tbl_0_12 coeff105Tbl_0_13 coeff105Tbl_d1 coeff105Tbl_d1
def coeff105Tbl : Oct3 (Nat) := .mk coeff105Tbl_1_0 coeff105Tbl_1_1 coeff105Tbl_d2 coeff105Tbl_d2 coeff105Tbl_d2 coeff105Tbl_d2 coeff105Tbl_d2 coeff105Tbl_d2

def coeff105 (i : Nat) : Nat := get3 coeff105Tbl i

private def pivRowTbl_0_0_0 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_0_0_1 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_0_0_2 : Oct (Bool) := .mk false false false true true false true true
private def pivRowTbl_0_0_3 : Oct (Bool) := .mk true true false true true false false false
private def pivRowTbl_0_0_4 : Oct (Bool) := .mk false false true true false true true true
private def pivRowTbl_0_0_5 : Oct (Bool) := .mk true false true true false false true true
private def pivRowTbl_0_0_6 : Oct (Bool) := .mk false true true false false false false true
private def pivRowTbl_0_0_7 : Oct (Bool) := .mk true false true true false true true false
private def pivRowTbl_0_0_8 : Oct (Bool) := .mk true true false false false false true true
private def pivRowTbl_0_0_9 : Oct (Bool) := .mk false true true true true false true true
private def pivRowTbl_0_0_10 : Oct (Bool) := .mk false false true true false true true false
private def pivRowTbl_0_0_11 : Oct (Bool) := .mk false false true true false true true false
private def pivRowTbl_0_0_12 : Oct (Bool) := .mk false true true false true true false false
private def pivRowTbl_0_0_13 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_0_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_0_d2 : Oct2 (Bool) := emptyOct pivRowTbl_0_d1
private def pivRowTbl_0_1_0 : Oct2 (Bool) := .mk pivRowTbl_0_0_0 pivRowTbl_0_0_1 pivRowTbl_0_0_2 pivRowTbl_0_0_3 pivRowTbl_0_0_4 pivRowTbl_0_0_5 pivRowTbl_0_0_6 pivRowTbl_0_0_7
private def pivRowTbl_0_1_1 : Oct2 (Bool) := .mk pivRowTbl_0_0_8 pivRowTbl_0_0_9 pivRowTbl_0_0_10 pivRowTbl_0_0_11 pivRowTbl_0_0_12 pivRowTbl_0_0_13 pivRowTbl_0_d1 pivRowTbl_0_d1
def pivRowTbl_0 : Oct3 (Bool) := .mk pivRowTbl_0_1_0 pivRowTbl_0_1_1 pivRowTbl_0_d2 pivRowTbl_0_d2 pivRowTbl_0_d2 pivRowTbl_0_d2 pivRowTbl_0_d2 pivRowTbl_0_d2

private def pivRowTbl_1_0_0 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_1_0_1 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_1_0_2 : Oct (Bool) := .mk false false true false true true true false
private def pivRowTbl_1_0_3 : Oct (Bool) := .mk false true true true false true false false
private def pivRowTbl_1_0_4 : Oct (Bool) := .mk false true false true true true false false
private def pivRowTbl_1_0_5 : Oct (Bool) := .mk true true true false true true false true
private def pivRowTbl_1_0_6 : Oct (Bool) := .mk true false true false true true false false
private def pivRowTbl_1_0_7 : Oct (Bool) := .mk false false true true true true false true
private def pivRowTbl_1_0_8 : Oct (Bool) := .mk true false false true true false true true
private def pivRowTbl_1_0_9 : Oct (Bool) := .mk false false false false true true false true
private def pivRowTbl_1_0_10 : Oct (Bool) := .mk true false false false false true true false
private def pivRowTbl_1_0_11 : Oct (Bool) := .mk true true true false true true false true
private def pivRowTbl_1_0_12 : Oct (Bool) := .mk false true true false false false false true
private def pivRowTbl_1_0_13 : Oct (Bool) := .mk true false false false false false false false
private def pivRowTbl_1_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_1_d2 : Oct2 (Bool) := emptyOct pivRowTbl_1_d1
private def pivRowTbl_1_1_0 : Oct2 (Bool) := .mk pivRowTbl_1_0_0 pivRowTbl_1_0_1 pivRowTbl_1_0_2 pivRowTbl_1_0_3 pivRowTbl_1_0_4 pivRowTbl_1_0_5 pivRowTbl_1_0_6 pivRowTbl_1_0_7
private def pivRowTbl_1_1_1 : Oct2 (Bool) := .mk pivRowTbl_1_0_8 pivRowTbl_1_0_9 pivRowTbl_1_0_10 pivRowTbl_1_0_11 pivRowTbl_1_0_12 pivRowTbl_1_0_13 pivRowTbl_1_d1 pivRowTbl_1_d1
def pivRowTbl_1 : Oct3 (Bool) := .mk pivRowTbl_1_1_0 pivRowTbl_1_1_1 pivRowTbl_1_d2 pivRowTbl_1_d2 pivRowTbl_1_d2 pivRowTbl_1_d2 pivRowTbl_1_d2 pivRowTbl_1_d2

private def pivRowTbl_2_0_0 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_2_0_1 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_2_0_2 : Oct (Bool) := .mk true true false false false false true true
private def pivRowTbl_2_0_3 : Oct (Bool) := .mk true false true true false true false true
private def pivRowTbl_2_0_4 : Oct (Bool) := .mk true false true true false false false false
private def pivRowTbl_2_0_5 : Oct (Bool) := .mk true true false true true false false false
private def pivRowTbl_2_0_6 : Oct (Bool) := .mk false true true false true true true true
private def pivRowTbl_2_0_7 : Oct (Bool) := .mk false true true false false true true false
private def pivRowTbl_2_0_8 : Oct (Bool) := .mk false false false true true true false true
private def pivRowTbl_2_0_9 : Oct (Bool) := .mk true false true true false true false true
private def pivRowTbl_2_0_10 : Oct (Bool) := .mk true true true false true false true false
private def pivRowTbl_2_0_11 : Oct (Bool) := .mk false false true false true false true true
private def pivRowTbl_2_0_12 : Oct (Bool) := .mk true true false true false true false false
private def pivRowTbl_2_0_13 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_2_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_2_d2 : Oct2 (Bool) := emptyOct pivRowTbl_2_d1
private def pivRowTbl_2_1_0 : Oct2 (Bool) := .mk pivRowTbl_2_0_0 pivRowTbl_2_0_1 pivRowTbl_2_0_2 pivRowTbl_2_0_3 pivRowTbl_2_0_4 pivRowTbl_2_0_5 pivRowTbl_2_0_6 pivRowTbl_2_0_7
private def pivRowTbl_2_1_1 : Oct2 (Bool) := .mk pivRowTbl_2_0_8 pivRowTbl_2_0_9 pivRowTbl_2_0_10 pivRowTbl_2_0_11 pivRowTbl_2_0_12 pivRowTbl_2_0_13 pivRowTbl_2_d1 pivRowTbl_2_d1
def pivRowTbl_2 : Oct3 (Bool) := .mk pivRowTbl_2_1_0 pivRowTbl_2_1_1 pivRowTbl_2_d2 pivRowTbl_2_d2 pivRowTbl_2_d2 pivRowTbl_2_d2 pivRowTbl_2_d2 pivRowTbl_2_d2

private def pivRowTbl_3_0_0 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_3_0_1 : Oct (Bool) := .mk false false false false false false false true
private def pivRowTbl_3_0_2 : Oct (Bool) := .mk false true false false false true false true
private def pivRowTbl_3_0_3 : Oct (Bool) := .mk false true true true true false true false
private def pivRowTbl_3_0_4 : Oct (Bool) := .mk true true false true false true true false
private def pivRowTbl_3_0_5 : Oct (Bool) := .mk false false false true true false false false
private def pivRowTbl_3_0_6 : Oct (Bool) := .mk true false true true true false false true
private def pivRowTbl_3_0_7 : Oct (Bool) := .mk true true false true true false true false
private def pivRowTbl_3_0_8 : Oct (Bool) := .mk true true true true false true false true
private def pivRowTbl_3_0_9 : Oct (Bool) := .mk false false false false true true false false
private def pivRowTbl_3_0_10 : Oct (Bool) := .mk false false true true true false true true
private def pivRowTbl_3_0_11 : Oct (Bool) := .mk false true true true false false true true
private def pivRowTbl_3_0_12 : Oct (Bool) := .mk true false true false false false true false
private def pivRowTbl_3_0_13 : Oct (Bool) := .mk true false false false false false false false
private def pivRowTbl_3_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_3_d2 : Oct2 (Bool) := emptyOct pivRowTbl_3_d1
private def pivRowTbl_3_1_0 : Oct2 (Bool) := .mk pivRowTbl_3_0_0 pivRowTbl_3_0_1 pivRowTbl_3_0_2 pivRowTbl_3_0_3 pivRowTbl_3_0_4 pivRowTbl_3_0_5 pivRowTbl_3_0_6 pivRowTbl_3_0_7
private def pivRowTbl_3_1_1 : Oct2 (Bool) := .mk pivRowTbl_3_0_8 pivRowTbl_3_0_9 pivRowTbl_3_0_10 pivRowTbl_3_0_11 pivRowTbl_3_0_12 pivRowTbl_3_0_13 pivRowTbl_3_d1 pivRowTbl_3_d1
def pivRowTbl_3 : Oct3 (Bool) := .mk pivRowTbl_3_1_0 pivRowTbl_3_1_1 pivRowTbl_3_d2 pivRowTbl_3_d2 pivRowTbl_3_d2 pivRowTbl_3_d2 pivRowTbl_3_d2 pivRowTbl_3_d2

private def pivRowTbl_4_0_0 : Oct (Bool) := .mk false false false false true true false true
private def pivRowTbl_4_0_1 : Oct (Bool) := .mk true true true false true true false false
private def pivRowTbl_4_0_2 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_4_0_3 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_4_0_4 : Oct (Bool) := .mk false false true true false true true true
private def pivRowTbl_4_0_5 : Oct (Bool) := .mk true false true true false false true true
private def pivRowTbl_4_0_6 : Oct (Bool) := .mk false false false false true true true false
private def pivRowTbl_4_0_7 : Oct (Bool) := .mk true true false true false true true false
private def pivRowTbl_4_0_8 : Oct (Bool) := .mk false false false true true true false true
private def pivRowTbl_4_0_9 : Oct (Bool) := .mk true false true true true false false false
private def pivRowTbl_4_0_10 : Oct (Bool) := .mk false true true false true true false false
private def pivRowTbl_4_0_11 : Oct (Bool) := .mk true true true true false false false false
private def pivRowTbl_4_0_12 : Oct (Bool) := .mk true true false true true false false true
private def pivRowTbl_4_0_13 : Oct (Bool) := .mk true false false false false false false false
private def pivRowTbl_4_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_4_d2 : Oct2 (Bool) := emptyOct pivRowTbl_4_d1
private def pivRowTbl_4_1_0 : Oct2 (Bool) := .mk pivRowTbl_4_0_0 pivRowTbl_4_0_1 pivRowTbl_4_0_2 pivRowTbl_4_0_3 pivRowTbl_4_0_4 pivRowTbl_4_0_5 pivRowTbl_4_0_6 pivRowTbl_4_0_7
private def pivRowTbl_4_1_1 : Oct2 (Bool) := .mk pivRowTbl_4_0_8 pivRowTbl_4_0_9 pivRowTbl_4_0_10 pivRowTbl_4_0_11 pivRowTbl_4_0_12 pivRowTbl_4_0_13 pivRowTbl_4_d1 pivRowTbl_4_d1
def pivRowTbl_4 : Oct3 (Bool) := .mk pivRowTbl_4_1_0 pivRowTbl_4_1_1 pivRowTbl_4_d2 pivRowTbl_4_d2 pivRowTbl_4_d2 pivRowTbl_4_d2 pivRowTbl_4_d2 pivRowTbl_4_d2

private def pivRowTbl_5_0_0 : Oct (Bool) := .mk false false false true false true true true
private def pivRowTbl_5_0_1 : Oct (Bool) := .mk false false true true true false true false
private def pivRowTbl_5_0_2 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_5_0_3 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_5_0_4 : Oct (Bool) := .mk false true false true true true false false
private def pivRowTbl_5_0_5 : Oct (Bool) := .mk true true true false true true false true
private def pivRowTbl_5_0_6 : Oct (Bool) := .mk false false false true false true false true
private def pivRowTbl_5_0_7 : Oct (Bool) := .mk true true true false true true false false
private def pivRowTbl_5_0_8 : Oct (Bool) := .mk false false true true false true true false
private def pivRowTbl_5_0_9 : Oct (Bool) := .mk false true true false true true false false
private def pivRowTbl_5_0_10 : Oct (Bool) := .mk false false true true true false true true
private def pivRowTbl_5_0_11 : Oct (Bool) := .mk false true true false true false false false
private def pivRowTbl_5_0_12 : Oct (Bool) := .mk true false true false true true true true
private def pivRowTbl_5_0_13 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_5_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_5_d2 : Oct2 (Bool) := emptyOct pivRowTbl_5_d1
private def pivRowTbl_5_1_0 : Oct2 (Bool) := .mk pivRowTbl_5_0_0 pivRowTbl_5_0_1 pivRowTbl_5_0_2 pivRowTbl_5_0_3 pivRowTbl_5_0_4 pivRowTbl_5_0_5 pivRowTbl_5_0_6 pivRowTbl_5_0_7
private def pivRowTbl_5_1_1 : Oct2 (Bool) := .mk pivRowTbl_5_0_8 pivRowTbl_5_0_9 pivRowTbl_5_0_10 pivRowTbl_5_0_11 pivRowTbl_5_0_12 pivRowTbl_5_0_13 pivRowTbl_5_d1 pivRowTbl_5_d1
def pivRowTbl_5 : Oct3 (Bool) := .mk pivRowTbl_5_1_0 pivRowTbl_5_1_1 pivRowTbl_5_d2 pivRowTbl_5_d2 pivRowTbl_5_d2 pivRowTbl_5_d2 pivRowTbl_5_d2 pivRowTbl_5_d2

private def pivRowTbl_6_0_0 : Oct (Bool) := .mk false true true false false false false true
private def pivRowTbl_6_0_1 : Oct (Bool) := .mk true true false true true false true false
private def pivRowTbl_6_0_2 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_6_0_3 : Oct (Bool) := .mk false false false false false false false true
private def pivRowTbl_6_0_4 : Oct (Bool) := .mk true false false false false true true true
private def pivRowTbl_6_0_5 : Oct (Bool) := .mk false true true false true false false false
private def pivRowTbl_6_0_6 : Oct (Bool) := .mk false true true false true true true true
private def pivRowTbl_6_0_7 : Oct (Bool) := .mk false true true false false true true false
private def pivRowTbl_6_0_8 : Oct (Bool) := .mk true true false false false false true true
private def pivRowTbl_6_0_9 : Oct (Bool) := .mk false true true true false true true true
private def pivRowTbl_6_0_10 : Oct (Bool) := .mk false false false false true true false true
private def pivRowTbl_6_0_11 : Oct (Bool) := .mk false true true false true true true false
private def pivRowTbl_6_0_12 : Oct (Bool) := .mk false false false true true false true false
private def pivRowTbl_6_0_13 : Oct (Bool) := .mk true false false false false false false false
private def pivRowTbl_6_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_6_d2 : Oct2 (Bool) := emptyOct pivRowTbl_6_d1
private def pivRowTbl_6_1_0 : Oct2 (Bool) := .mk pivRowTbl_6_0_0 pivRowTbl_6_0_1 pivRowTbl_6_0_2 pivRowTbl_6_0_3 pivRowTbl_6_0_4 pivRowTbl_6_0_5 pivRowTbl_6_0_6 pivRowTbl_6_0_7
private def pivRowTbl_6_1_1 : Oct2 (Bool) := .mk pivRowTbl_6_0_8 pivRowTbl_6_0_9 pivRowTbl_6_0_10 pivRowTbl_6_0_11 pivRowTbl_6_0_12 pivRowTbl_6_0_13 pivRowTbl_6_d1 pivRowTbl_6_d1
def pivRowTbl_6 : Oct3 (Bool) := .mk pivRowTbl_6_1_0 pivRowTbl_6_1_1 pivRowTbl_6_d2 pivRowTbl_6_d2 pivRowTbl_6_d2 pivRowTbl_6_d2 pivRowTbl_6_d2 pivRowTbl_6_d2

private def pivRowTbl_7_0_0 : Oct (Bool) := .mk true false true false false false true false
private def pivRowTbl_7_0_1 : Oct (Bool) := .mk true false true true true true false false
private def pivRowTbl_7_0_2 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_7_0_3 : Oct (Bool) := .mk false false false false false false true false
private def pivRowTbl_7_0_4 : Oct (Bool) := .mk true false false false true false true false
private def pivRowTbl_7_0_5 : Oct (Bool) := .mk true true true true false false false false
private def pivRowTbl_7_0_6 : Oct (Bool) := .mk true false true true true false false true
private def pivRowTbl_7_0_7 : Oct (Bool) := .mk true true false true true false true true
private def pivRowTbl_7_0_8 : Oct (Bool) := .mk true false false false false true true false
private def pivRowTbl_7_0_9 : Oct (Bool) := .mk true false true false true true false true
private def pivRowTbl_7_0_10 : Oct (Bool) := .mk true false false false false true true false
private def pivRowTbl_7_0_11 : Oct (Bool) := .mk true true true true false true false true
private def pivRowTbl_7_0_12 : Oct (Bool) := .mk false false false true false true true true
private def pivRowTbl_7_0_13 : Oct (Bool) := .mk false false false false false false false false
private def pivRowTbl_7_d1 : Oct (Bool) := emptyOct (false)
private def pivRowTbl_7_d2 : Oct2 (Bool) := emptyOct pivRowTbl_7_d1
private def pivRowTbl_7_1_0 : Oct2 (Bool) := .mk pivRowTbl_7_0_0 pivRowTbl_7_0_1 pivRowTbl_7_0_2 pivRowTbl_7_0_3 pivRowTbl_7_0_4 pivRowTbl_7_0_5 pivRowTbl_7_0_6 pivRowTbl_7_0_7
private def pivRowTbl_7_1_1 : Oct2 (Bool) := .mk pivRowTbl_7_0_8 pivRowTbl_7_0_9 pivRowTbl_7_0_10 pivRowTbl_7_0_11 pivRowTbl_7_0_12 pivRowTbl_7_0_13 pivRowTbl_7_d1 pivRowTbl_7_d1
def pivRowTbl_7 : Oct3 (Bool) := .mk pivRowTbl_7_1_0 pivRowTbl_7_1_1 pivRowTbl_7_d2 pivRowTbl_7_d2 pivRowTbl_7_d2 pivRowTbl_7_d2 pivRowTbl_7_d2 pivRowTbl_7_d2

def pivRow (k j : Nat) : Bool :=
  match k with
  | 0 => get3 pivRowTbl_0 j
  | 1 => get3 pivRowTbl_1 j
  | 2 => get3 pivRowTbl_2 j
  | 3 => get3 pivRowTbl_3 j
  | 4 => get3 pivRowTbl_4 j
  | 5 => get3 pivRowTbl_5 j
  | 6 => get3 pivRowTbl_6 j
  | _ => get3 pivRowTbl_7 j

def bit8 (r k : Nat) : Bool :=
  match k with
  | 0 => r % 2 == 1
  | 1 => (r / 2) % 2 == 1
  | 2 => (r / 4) % 2 == 1
  | 3 => (r / 8) % 2 == 1
  | 4 => (r / 16) % 2 == 1
  | 5 => (r / 32) % 2 == 1
  | 6 => (r / 64) % 2 == 1
  | _ => (r / 128) % 2 == 1

/-- Coordinate `j` of the `r`-th vector in the 8-dimensional row space `row(H)` (`r < 256`). -/
def rowBit (r j : Nat) : Bool :=
  xor (bit8 r 0 && pivRow 0 j)
    (xor (bit8 r 1 && pivRow 1 j)
      (xor (bit8 r 2 && pivRow 2 j)
        (xor (bit8 r 3 && pivRow 3 j)
          (xor (bit8 r 4 && pivRow 4 j)
            (xor (bit8 r 5 && pivRow 5 j)
              (xor (bit8 r 6 && pivRow 6 j)
                (bit8 r 7 && pivRow 7 j)))))))

/-- Exact GF(2) bilinear form `<row(rx), row(ry)>_H` on `Fin 256 × Fin 256`. -/
def pair8 (rx ry : Nat) : Bool :=
  xor (bit8 rx 0 && rowBit ry (piv8 0))
    (xor (bit8 rx 1 && rowBit ry (piv8 1))
      (xor (bit8 rx 2 && rowBit ry (piv8 2))
        (xor (bit8 rx 3 && rowBit ry (piv8 3))
          (xor (bit8 rx 4 && rowBit ry (piv8 4))
            (xor (bit8 rx 5 && rowBit ry (piv8 5))
              (xor (bit8 rx 6 && rowBit ry (piv8 6))
                (bit8 rx 7 && rowBit ry (piv8 7))))))))

private def pivToRTbl_0_0 : Oct (Nat) := .mk 0 128 64 192 32 160 96 224
private def pivToRTbl_0_1 : Oct (Nat) := .mk 16 144 80 208 48 176 112 240
private def pivToRTbl_0_2 : Oct (Nat) := .mk 8 136 72 200 40 168 104 232
private def pivToRTbl_0_3 : Oct (Nat) := .mk 24 152 88 216 56 184 120 248
private def pivToRTbl_0_4 : Oct (Nat) := .mk 4 132 68 196 36 164 100 228
private def pivToRTbl_0_5 : Oct (Nat) := .mk 20 148 84 212 52 180 116 244
private def pivToRTbl_0_6 : Oct (Nat) := .mk 12 140 76 204 44 172 108 236
private def pivToRTbl_0_7 : Oct (Nat) := .mk 28 156 92 220 60 188 124 252
private def pivToRTbl_0_8 : Oct (Nat) := .mk 2 130 66 194 34 162 98 226
private def pivToRTbl_0_9 : Oct (Nat) := .mk 18 146 82 210 50 178 114 242
private def pivToRTbl_0_10 : Oct (Nat) := .mk 10 138 74 202 42 170 106 234
private def pivToRTbl_0_11 : Oct (Nat) := .mk 26 154 90 218 58 186 122 250
private def pivToRTbl_0_12 : Oct (Nat) := .mk 6 134 70 198 38 166 102 230
private def pivToRTbl_0_13 : Oct (Nat) := .mk 22 150 86 214 54 182 118 246
private def pivToRTbl_0_14 : Oct (Nat) := .mk 14 142 78 206 46 174 110 238
private def pivToRTbl_0_15 : Oct (Nat) := .mk 30 158 94 222 62 190 126 254
private def pivToRTbl_0_16 : Oct (Nat) := .mk 1 129 65 193 33 161 97 225
private def pivToRTbl_0_17 : Oct (Nat) := .mk 17 145 81 209 49 177 113 241
private def pivToRTbl_0_18 : Oct (Nat) := .mk 9 137 73 201 41 169 105 233
private def pivToRTbl_0_19 : Oct (Nat) := .mk 25 153 89 217 57 185 121 249
private def pivToRTbl_0_20 : Oct (Nat) := .mk 5 133 69 197 37 165 101 229
private def pivToRTbl_0_21 : Oct (Nat) := .mk 21 149 85 213 53 181 117 245
private def pivToRTbl_0_22 : Oct (Nat) := .mk 13 141 77 205 45 173 109 237
private def pivToRTbl_0_23 : Oct (Nat) := .mk 29 157 93 221 61 189 125 253
private def pivToRTbl_0_24 : Oct (Nat) := .mk 3 131 67 195 35 163 99 227
private def pivToRTbl_0_25 : Oct (Nat) := .mk 19 147 83 211 51 179 115 243
private def pivToRTbl_0_26 : Oct (Nat) := .mk 11 139 75 203 43 171 107 235
private def pivToRTbl_0_27 : Oct (Nat) := .mk 27 155 91 219 59 187 123 251
private def pivToRTbl_0_28 : Oct (Nat) := .mk 7 135 71 199 39 167 103 231
private def pivToRTbl_0_29 : Oct (Nat) := .mk 23 151 87 215 55 183 119 247
private def pivToRTbl_0_30 : Oct (Nat) := .mk 15 143 79 207 47 175 111 239
private def pivToRTbl_0_31 : Oct (Nat) := .mk 31 159 95 223 63 191 127 255
private def pivToRTbl_d1 : Oct (Nat) := emptyOct (0)
private def pivToRTbl_d2 : Oct2 (Nat) := emptyOct pivToRTbl_d1
private def pivToRTbl_1_0 : Oct2 (Nat) := .mk pivToRTbl_0_0 pivToRTbl_0_1 pivToRTbl_0_2 pivToRTbl_0_3 pivToRTbl_0_4 pivToRTbl_0_5 pivToRTbl_0_6 pivToRTbl_0_7
private def pivToRTbl_1_1 : Oct2 (Nat) := .mk pivToRTbl_0_8 pivToRTbl_0_9 pivToRTbl_0_10 pivToRTbl_0_11 pivToRTbl_0_12 pivToRTbl_0_13 pivToRTbl_0_14 pivToRTbl_0_15
private def pivToRTbl_1_2 : Oct2 (Nat) := .mk pivToRTbl_0_16 pivToRTbl_0_17 pivToRTbl_0_18 pivToRTbl_0_19 pivToRTbl_0_20 pivToRTbl_0_21 pivToRTbl_0_22 pivToRTbl_0_23
private def pivToRTbl_1_3 : Oct2 (Nat) := .mk pivToRTbl_0_24 pivToRTbl_0_25 pivToRTbl_0_26 pivToRTbl_0_27 pivToRTbl_0_28 pivToRTbl_0_29 pivToRTbl_0_30 pivToRTbl_0_31
def pivToRTbl : Oct3 (Nat) := .mk pivToRTbl_1_0 pivToRTbl_1_1 pivToRTbl_1_2 pivToRTbl_1_3 pivToRTbl_d2 pivToRTbl_d2 pivToRTbl_d2 pivToRTbl_d2

/-- Given the 8 pivot-coordinate bits of any vector `v ∈ row(H)`, returns its unique index `r < 256`. -/
def pivToR (pm : Nat) : Nat := get3 pivToRTbl pm

def pivMask (f : Nat → Bool) : Nat :=
  (if f (piv8 0) then 1 else 0) + (if f (piv8 1) then 2 else 0) +
  (if f (piv8 2) then 4 else 0) + (if f (piv8 3) then 8 else 0) +
  (if f (piv8 4) then 16 else 0) + (if f (piv8 5) then 32 else 0) +
  (if f (piv8 6) then 64 else 0) + (if f (piv8 7) then 128 else 0)

def reconFromPivs (f : Nat → Bool) (j : Nat) : Bool :=
  let c := coeff105 j
  xor (bit8 c 0 && f (piv8 0))
    (xor (bit8 c 1 && f (piv8 1))
      (xor (bit8 c 2 && f (piv8 2))
        (xor (bit8 c 3 && f (piv8 3))
          (xor (bit8 c 4 && f (piv8 4))
            (xor (bit8 c 5 && f (piv8 5))
              (xor (bit8 c 6 && f (piv8 6))
                (bit8 c 7 && f (piv8 7))))))))

/-! ### 3. Two-stage `S_8`-orbit collapse into 13 canonical orbits -/

def canonX (c : Nat) : Nat :=
  match c with
  | 0 => 1
  | 1 => 18
  | _ => 24

def orbRep (o : Nat) : Nat × Nat :=
  match o with
  | 0  => (1, 128)
  | 1  => (1, 129)
  | 2  => (1, 132)
  | 3  => (1, 133)
  | 4  => (18, 8)
  | 5  => (18, 24)
  | 6  => (18, 140)
  | 7  => (18, 141)
  | 8  => (24, 8)
  | 9  => (24, 10)
  | 10 => (24, 18)
  | 11 => (24, 44)
  | _  => (24, 173)

private def stage1RepTbl_0_0 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage1RepTbl_0_1 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage1RepTbl_0_2 : Oct (Nat) := .mk 0 0 1 1 0 0 0 0
private def stage1RepTbl_0_3 : Oct (Nat) := .mk 2 2 2 2 2 2 2 2
private def stage1RepTbl_0_4 : Oct (Nat) := .mk 0 1 0 1 2 2 2 2
private def stage1RepTbl_0_5 : Oct (Nat) := .mk 0 0 0 0 2 2 2 2
private def stage1RepTbl_0_6 : Oct (Nat) := .mk 0 1 1 0 2 2 2 2
private def stage1RepTbl_0_7 : Oct (Nat) := .mk 2 2 2 2 0 0 0 0
private def stage1RepTbl_0_8 : Oct (Nat) := .mk 0 0 2 2 0 0 2 2
private def stage1RepTbl_0_9 : Oct (Nat) := .mk 1 0 2 2 1 0 2 2
private def stage1RepTbl_0_10 : Oct (Nat) := .mk 0 0 2 2 0 0 2 2
private def stage1RepTbl_0_11 : Oct (Nat) := .mk 2 2 0 1 2 2 1 0
private def stage1RepTbl_0_12 : Oct (Nat) := .mk 0 0 2 2 2 2 0 0
private def stage1RepTbl_0_13 : Oct (Nat) := .mk 0 1 2 2 2 2 0 1
private def stage1RepTbl_0_14 : Oct (Nat) := .mk 0 0 2 2 2 2 0 0
private def stage1RepTbl_0_15 : Oct (Nat) := .mk 2 2 1 0 0 1 2 2
private def stage1RepTbl_0_16 : Oct (Nat) := .mk 0 2 0 2 1 2 0 2
private def stage1RepTbl_0_17 : Oct (Nat) := .mk 0 2 0 2 1 2 0 2
private def stage1RepTbl_0_18 : Oct (Nat) := .mk 0 2 0 2 0 2 1 2
private def stage1RepTbl_0_19 : Oct (Nat) := .mk 2 0 2 0 2 0 2 1
private def stage1RepTbl_0_20 : Oct (Nat) := .mk 0 2 0 2 2 0 2 1
private def stage1RepTbl_0_21 : Oct (Nat) := .mk 0 2 0 2 2 1 2 0
private def stage1RepTbl_0_22 : Oct (Nat) := .mk 0 2 0 2 2 1 2 0
private def stage1RepTbl_0_23 : Oct (Nat) := .mk 2 0 2 0 0 2 1 2
private def stage1RepTbl_0_24 : Oct (Nat) := .mk 0 2 2 0 1 2 2 0
private def stage1RepTbl_0_25 : Oct (Nat) := .mk 1 2 2 0 0 2 2 0
private def stage1RepTbl_0_26 : Oct (Nat) := .mk 0 2 2 0 0 2 2 1
private def stage1RepTbl_0_27 : Oct (Nat) := .mk 2 0 1 2 2 0 0 2
private def stage1RepTbl_0_28 : Oct (Nat) := .mk 0 2 2 0 2 1 0 2
private def stage1RepTbl_0_29 : Oct (Nat) := .mk 0 2 2 1 2 0 0 2
private def stage1RepTbl_0_30 : Oct (Nat) := .mk 0 2 2 0 2 0 1 2
private def stage1RepTbl_0_31 : Oct (Nat) := .mk 2 1 0 2 0 2 2 0
private def stage1RepTbl_d1 : Oct (Nat) := emptyOct (0)
private def stage1RepTbl_d2 : Oct2 (Nat) := emptyOct stage1RepTbl_d1
private def stage1RepTbl_1_0 : Oct2 (Nat) := .mk stage1RepTbl_0_0 stage1RepTbl_0_1 stage1RepTbl_0_2 stage1RepTbl_0_3 stage1RepTbl_0_4 stage1RepTbl_0_5 stage1RepTbl_0_6 stage1RepTbl_0_7
private def stage1RepTbl_1_1 : Oct2 (Nat) := .mk stage1RepTbl_0_8 stage1RepTbl_0_9 stage1RepTbl_0_10 stage1RepTbl_0_11 stage1RepTbl_0_12 stage1RepTbl_0_13 stage1RepTbl_0_14 stage1RepTbl_0_15
private def stage1RepTbl_1_2 : Oct2 (Nat) := .mk stage1RepTbl_0_16 stage1RepTbl_0_17 stage1RepTbl_0_18 stage1RepTbl_0_19 stage1RepTbl_0_20 stage1RepTbl_0_21 stage1RepTbl_0_22 stage1RepTbl_0_23
private def stage1RepTbl_1_3 : Oct2 (Nat) := .mk stage1RepTbl_0_24 stage1RepTbl_0_25 stage1RepTbl_0_26 stage1RepTbl_0_27 stage1RepTbl_0_28 stage1RepTbl_0_29 stage1RepTbl_0_30 stage1RepTbl_0_31
def stage1RepTbl : Oct3 (Nat) := .mk stage1RepTbl_1_0 stage1RepTbl_1_1 stage1RepTbl_1_2 stage1RepTbl_1_3 stage1RepTbl_d2 stage1RepTbl_d2 stage1RepTbl_d2 stage1RepTbl_d2
private def stage1PermTbl_0_0 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 2 3 4 5 6 0 7 1), (.mk 5 7 0 1 2 3 4 6)) ((.mk 2 3 4 5 0 6 7 1), (.mk 4 7 0 1 2 3 5 6)) ((.mk 4 5 6 0 7 1 2 3), (.mk 3 5 6 7 0 1 2 4)) ((.mk 4 5 0 6 7 1 2 3), (.mk 2 5 6 7 0 1 3 4)) ((.mk 6 7 1 4 2 3 5 0), (.mk 7 2 4 5 3 6 0 1)) ((.mk 6 7 1 4 2 3 0 5), (.mk 6 2 4 5 3 7 0 1))
private def stage1PermTbl_0_1 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 3 4 6 5 0 7 1), (.mk 5 7 0 1 2 4 3 6)) ((.mk 6 7 1 2 4 3 5 0), (.mk 7 2 3 5 4 6 0 1)) ((.mk 2 3 6 4 5 0 7 1), (.mk 5 7 0 1 3 4 2 6)) ((.mk 6 7 2 1 4 3 5 0), (.mk 7 3 2 5 4 6 0 1)) ((.mk 2 3 4 0 5 6 7 1), (.mk 3 7 0 1 2 4 5 6)) ((.mk 6 7 1 2 4 3 0 5), (.mk 6 2 3 5 4 7 0 1)) ((.mk 6 7 2 1 4 3 0 5), (.mk 6 3 2 5 4 7 0 1)) ((.mk 2 3 0 4 5 6 7 1), (.mk 2 7 0 1 3 4 5 6))
private def stage1PermTbl_0_2 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 6 0 7 1 2 3 4 5), (.mk 1 3 4 5 6 7 0 2)) ((.mk 0 6 7 1 2 3 4 5), (.mk 0 3 4 5 6 7 1 2)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 1 0 2 3 4 5 6 7), (.mk 1 0 2 3 4 5 6 7)) ((.mk 1 4 2 3 5 0 6 7), (.mk 5 0 2 3 1 4 6 7)) ((.mk 1 4 2 3 0 5 6 7), (.mk 4 0 2 3 1 5 6 7)) ((.mk 7 1 2 3 4 5 6 0), (.mk 7 1 2 3 4 5 6 0)) ((.mk 3 0 4 5 6 7 1 2), (.mk 1 6 7 0 2 3 4 5))
private def stage1PermTbl_0_3 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 1 0 2 3 4 5 6 7), (.mk 1 0 2 3 4 5 6 7)) ((.mk 6 3 4 5 7 1 0 2), (.mk 6 5 7 1 2 3 0 4)) ((.mk 3 6 4 5 7 1 0 2), (.mk 6 5 7 0 2 3 1 4)) ((.mk 3 6 4 5 1 7 0 2), (.mk 6 4 7 0 2 3 1 5)) ((.mk 2 3 4 7 5 6 1 0), (.mk 7 6 0 1 2 4 5 3)) ((.mk 7 0 1 2 3 4 5 6), (.mk 1 2 3 4 5 6 7 0)) ((.mk 0 7 1 2 3 4 5 6), (.mk 0 2 3 4 5 6 7 1))
private def stage1PermTbl_0_4 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 4 3 5 6 0 7 1), (.mk 5 7 0 2 1 3 4 6)) ((.mk 6 0 7 1 2 3 4 5), (.mk 1 3 4 5 6 7 0 2)) ((.mk 4 2 3 5 6 0 7 1), (.mk 5 7 1 2 0 3 4 6)) ((.mk 0 6 7 1 2 3 4 5), (.mk 0 3 4 5 6 7 1 2)) ((.mk 6 4 5 7 1 0 2 3), (.mk 5 4 6 7 1 2 0 3)) ((.mk 6 3 4 5 7 0 1 2), (.mk 5 6 7 1 2 3 0 4)) ((.mk 4 6 5 7 1 0 2 3), (.mk 5 4 6 7 0 2 1 3)) ((.mk 3 6 4 5 7 0 1 2), (.mk 5 6 7 0 2 3 1 4))
private def stage1PermTbl_0_5 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 1 4 2 3 5 6 0 7), (.mk 6 0 2 3 1 4 5 7)) ((.mk 6 3 4 5 0 7 1 2), (.mk 4 6 7 1 2 3 0 5)) ((.mk 4 1 2 3 5 6 0 7), (.mk 6 1 2 3 0 4 5 7)) ((.mk 3 6 4 5 0 7 1 2), (.mk 4 6 7 0 2 3 1 5)) ((.mk 6 7 1 0 2 3 4 5), (.mk 3 2 4 5 6 7 0 1)) ((.mk 6 7 0 1 2 3 4 5), (.mk 2 3 4 5 6 7 0 1)) ((.mk 7 6 1 0 2 3 4 5), (.mk 3 2 4 5 6 7 1 0)) ((.mk 7 6 0 1 2 3 4 5), (.mk 2 3 4 5 6 7 1 0))
private def stage1PermTbl_0_6 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 4 3 5 0 6 7 1), (.mk 4 7 0 2 1 3 5 6)) ((.mk 6 1 7 0 2 3 4 5), (.mk 3 1 4 5 6 7 0 2)) ((.mk 1 6 7 0 2 3 4 5), (.mk 3 0 4 5 6 7 1 2)) ((.mk 4 2 3 5 0 6 7 1), (.mk 4 7 1 2 0 3 5 6)) ((.mk 2 5 3 4 6 7 1 0), (.mk 7 6 0 2 3 1 4 5)) ((.mk 6 4 5 7 0 1 2 3), (.mk 4 5 6 7 1 2 0 3)) ((.mk 4 6 5 7 0 1 2 3), (.mk 4 5 6 7 0 2 1 3)) ((.mk 3 6 4 5 0 7 1 2), (.mk 4 6 7 0 2 3 1 5))
private def stage1PermTbl_0_7 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 5 6 0 7 1 2 3 4), (.mk 2 4 5 6 7 0 1 3)) ((.mk 5 6 7 0 1 2 3 4), (.mk 3 4 5 6 7 0 1 2)) ((.mk 6 5 7 0 1 2 3 4), (.mk 3 4 5 6 7 1 0 2)) ((.mk 6 5 0 7 1 2 3 4), (.mk 2 4 5 6 7 1 0 3)) ((.mk 5 0 6 7 1 2 3 4), (.mk 1 4 5 6 7 0 2 3)) ((.mk 4 1 2 3 6 5 0 7), (.mk 6 1 2 3 0 5 4 7)) ((.mk 1 4 2 3 6 5 0 7), (.mk 6 0 2 3 1 5 4 7)) ((.mk 0 5 6 7 1 2 3 4), (.mk 0 4 5 6 7 1 2 3))
private def stage1PermTbl_0_8 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 6 5 0 7 1 2 3), (.mk 3 5 6 7 0 2 1 4)) ((.mk 1 2 4 3 5 0 6 7), (.mk 5 0 1 3 2 4 6 7)) ((.mk 2 3 5 4 6 7 0 1), (.mk 6 7 0 1 3 2 4 5)) ((.mk 7 4 5 6 1 0 2 3), (.mk 5 4 6 7 1 2 3 0)) ((.mk 6 4 5 0 7 1 2 3), (.mk 3 5 6 7 1 2 0 4)) ((.mk 2 1 4 3 5 0 6 7), (.mk 5 1 0 3 2 4 6 7)) ((.mk 3 5 4 6 0 7 1 2), (.mk 4 6 7 0 2 1 3 5)) ((.mk 4 7 5 6 1 0 2 3), (.mk 5 4 6 7 0 2 3 1))
private def stage1PermTbl_0_9 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 5 6 0 7 1 2 3), (.mk 3 5 6 7 0 1 2 4)) ((.mk 7 1 2 4 3 5 6 0), (.mk 7 1 2 4 3 5 6 0)) ((.mk 3 2 6 4 5 7 0 1), (.mk 6 7 1 0 3 4 2 5)) ((.mk 2 3 6 4 5 7 1 0), (.mk 7 6 0 1 3 4 2 5)) ((.mk 4 5 6 1 7 0 2 3), (.mk 5 3 6 7 0 1 2 4)) ((.mk 7 1 2 4 3 5 0 6), (.mk 6 1 2 4 3 5 7 0)) ((.mk 2 3 6 4 5 7 0 1), (.mk 6 7 0 1 3 4 2 5)) ((.mk 3 2 6 4 5 7 1 0), (.mk 7 6 1 0 3 4 2 5))
private def stage1PermTbl_0_10 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 0 5 6 7 1 2 3), (.mk 1 5 6 7 0 2 3 4)) ((.mk 1 2 4 3 0 5 6 7), (.mk 4 0 1 3 2 5 6 7)) ((.mk 7 4 5 6 0 1 2 3), (.mk 4 5 6 7 1 2 3 0)) ((.mk 5 3 4 6 7 0 1 2), (.mk 5 6 7 1 2 0 3 4)) ((.mk 2 1 4 3 0 5 6 7), (.mk 4 1 0 3 2 5 6 7)) ((.mk 0 4 5 6 7 1 2 3), (.mk 0 5 6 7 1 2 3 4)) ((.mk 3 5 4 6 7 0 1 2), (.mk 5 6 7 0 2 1 3 4)) ((.mk 4 7 5 6 0 1 2 3), (.mk 4 5 6 7 0 2 3 1))
private def stage1PermTbl_0_11 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 3 2 4 6 5 7 1 0), (.mk 7 6 1 0 2 4 3 5)) ((.mk 3 5 4 7 6 0 1 2), (.mk 5 6 7 0 2 1 4 3)) ((.mk 7 1 4 2 3 5 0 6), (.mk 6 1 3 4 2 5 7 0)) ((.mk 4 5 1 6 7 0 2 3), (.mk 5 2 6 7 0 1 3 4)) ((.mk 5 3 4 7 6 0 1 2), (.mk 5 6 7 1 2 0 4 3)) ((.mk 2 3 4 6 5 7 1 0), (.mk 7 6 0 1 2 4 3 5)) ((.mk 4 5 0 6 7 1 2 3), (.mk 2 5 6 7 0 1 3 4)) ((.mk 7 1 4 2 3 5 6 0), (.mk 7 1 3 4 2 5 6 0))
private def stage1PermTbl_0_12 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 3 5 0 6 7 1 2), (.mk 3 6 7 1 0 2 4 5)) ((.mk 7 2 1 3 4 5 6 0), (.mk 7 2 1 3 4 5 6 0)) ((.mk 4 5 6 7 1 0 2 3), (.mk 5 4 6 7 0 1 2 3)) ((.mk 4 5 6 7 0 1 2 3), (.mk 4 5 6 7 0 1 2 3)) ((.mk 5 4 6 7 1 0 2 3), (.mk 5 4 6 7 1 0 2 3)) ((.mk 5 4 6 7 0 1 2 3), (.mk 4 5 6 7 1 0 2 3)) ((.mk 3 4 5 0 6 7 1 2), (.mk 3 6 7 0 1 2 4 5)) ((.mk 2 7 1 3 4 5 6 0), (.mk 7 2 0 3 4 5 6 1))
private def stage1PermTbl_0_13 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 7 2 1 4 3 6 5 0), (.mk 7 2 1 4 3 6 5 0)) ((.mk 7 0 1 2 3 4 5 6), (.mk 1 2 3 4 5 6 7 0)) ((.mk 7 5 6 1 0 2 3 4), (.mk 4 3 5 6 7 1 2 0)) ((.mk 4 0 5 6 7 1 2 3), (.mk 1 5 6 7 0 2 3 4)) ((.mk 5 7 6 1 0 2 3 4), (.mk 4 3 5 6 7 0 2 1)) ((.mk 0 4 5 6 7 1 2 3), (.mk 0 5 6 7 1 2 3 4)) ((.mk 2 7 1 4 3 6 5 0), (.mk 7 2 0 4 3 6 5 1)) ((.mk 0 7 1 2 3 4 5 6), (.mk 0 2 3 4 5 6 7 1))
private def stage1PermTbl_0_14 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 1 3 6 4 5 0 7), (.mk 6 1 0 2 4 5 3 7)) ((.mk 3 4 0 5 6 7 1 2), (.mk 2 6 7 0 1 3 4 5)) ((.mk 5 4 7 6 0 1 2 3), (.mk 4 5 6 7 1 0 3 2)) ((.mk 5 4 7 6 1 0 2 3), (.mk 5 4 6 7 1 0 3 2)) ((.mk 4 5 7 6 1 0 2 3), (.mk 5 4 6 7 0 1 3 2)) ((.mk 4 5 7 6 0 1 2 3), (.mk 4 5 6 7 0 1 3 2)) ((.mk 4 3 0 5 6 7 1 2), (.mk 2 6 7 1 0 3 4 5)) ((.mk 1 2 3 6 4 5 0 7), (.mk 6 0 1 2 4 5 3 7))
private def stage1PermTbl_0_15 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 5 3 4 1 6 7 0 2), (.mk 6 3 7 1 2 0 4 5)) ((.mk 4 3 7 5 6 1 0 2), (.mk 6 5 7 1 0 3 4 2)) ((.mk 6 5 0 7 1 2 3 4), (.mk 2 4 5 6 7 1 0 3)) ((.mk 0 5 2 7 1 4 3 6), (.mk 0 4 2 6 5 1 7 3)) ((.mk 5 0 2 7 1 4 3 6), (.mk 1 4 2 6 5 0 7 3)) ((.mk 5 6 0 7 1 2 3 4), (.mk 2 4 5 6 7 0 1 3)) ((.mk 3 4 7 5 6 1 0 2), (.mk 6 5 7 0 1 3 4 2)) ((.mk 3 5 4 1 6 7 0 2), (.mk 6 3 7 0 2 1 4 5))
private def stage1PermTbl_0_16 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 4 3 6 5 0 7 1), (.mk 5 7 0 2 1 4 3 6)) ((.mk 6 4 5 1 7 0 2 3), (.mk 5 3 6 7 1 2 0 4)) ((.mk 1 2 4 3 5 6 0 7), (.mk 6 0 1 3 2 4 5 7)) ((.mk 5 0 6 7 1 2 3 4), (.mk 1 4 5 6 7 0 2 3)) ((.mk 4 6 5 0 7 1 2 3), (.mk 3 5 6 7 0 2 1 4)) ((.mk 3 2 6 4 5 0 7 1), (.mk 5 7 1 0 3 4 2 6)) ((.mk 7 1 2 4 3 6 5 0), (.mk 7 1 2 4 3 6 5 0)) ((.mk 2 3 6 4 5 1 7 0), (.mk 7 5 0 1 3 4 2 6))
private def stage1PermTbl_0_17 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 2 3 6 5 0 7 1), (.mk 5 7 1 2 0 4 3 6)) ((.mk 4 6 5 1 7 0 2 3), (.mk 5 3 6 7 0 2 1 4)) ((.mk 2 1 4 3 5 6 0 7), (.mk 6 1 0 3 2 4 5 7)) ((.mk 0 5 6 7 1 2 3 4), (.mk 0 4 5 6 7 1 2 3)) ((.mk 6 4 5 0 7 1 2 3), (.mk 3 5 6 7 1 2 0 4)) ((.mk 2 3 6 4 5 0 7 1), (.mk 5 7 0 1 3 4 2 6)) ((.mk 7 1 2 4 3 0 5 6), (.mk 5 1 2 4 3 6 7 0)) ((.mk 0 2 3 4 6 5 1 7), (.mk 0 6 1 2 3 5 4 7))
private def stage1PermTbl_0_18 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 3 5 6 0 7 1 2), (.mk 4 6 7 1 0 2 3 5)) ((.mk 5 4 6 1 7 0 2 3), (.mk 5 3 6 7 1 0 2 4)) ((.mk 7 2 1 3 4 6 5 0), (.mk 7 2 1 3 4 6 5 0)) ((.mk 5 7 6 0 1 2 3 4), (.mk 3 4 5 6 7 0 2 1)) ((.mk 7 2 1 4 3 5 6 0), (.mk 7 2 1 4 3 5 6 0)) ((.mk 5 4 6 0 7 1 2 3), (.mk 3 5 6 7 1 0 2 4)) ((.mk 7 1 0 2 3 4 5 6), (.mk 2 1 3 4 5 6 7 0)) ((.mk 3 0 2 4 5 6 1 7), (.mk 1 6 2 0 3 4 5 7))
private def stage1PermTbl_0_19 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 5 6 1 7 0 2 3), (.mk 5 3 6 7 0 1 2 4)) ((.mk 3 4 5 6 0 7 1 2), (.mk 4 6 7 0 1 2 3 5)) ((.mk 7 5 6 0 1 2 3 4), (.mk 3 4 5 6 7 1 2 0)) ((.mk 2 7 1 3 4 6 5 0), (.mk 7 2 0 3 4 6 5 1)) ((.mk 4 5 6 0 7 1 2 3), (.mk 3 5 6 7 0 1 2 4)) ((.mk 2 7 1 4 3 5 6 0), (.mk 7 2 0 4 3 5 6 1)) ((.mk 0 3 2 4 5 6 1 7), (.mk 0 6 2 1 3 4 5 7)) ((.mk 1 7 0 2 3 4 5 6), (.mk 2 0 3 4 5 6 7 1))
private def stage1PermTbl_0_20 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 1 3 4 5 6 0 7), (.mk 6 1 0 2 3 4 5 7)) ((.mk 3 2 4 5 6 1 7 0), (.mk 7 5 1 0 2 3 4 6)) ((.mk 2 0 7 1 3 4 6 5), (.mk 1 3 0 4 5 7 6 2)) ((.mk 5 3 4 6 7 1 0 2), (.mk 6 5 7 1 2 0 3 4)) ((.mk 3 2 4 6 5 1 7 0), (.mk 7 5 1 0 2 4 3 6)) ((.mk 7 1 4 2 3 0 5 6), (.mk 5 1 3 4 2 6 7 0)) ((.mk 3 5 4 7 6 1 0 2), (.mk 6 5 7 0 2 1 4 3)) ((.mk 3 6 4 5 0 7 1 2), (.mk 4 6 7 0 2 3 1 5))
private def stage1PermTbl_0_21 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 7 1 3 4 6 5), (.mk 0 3 1 4 5 7 6 2)) ((.mk 3 5 4 6 7 1 0 2), (.mk 6 5 7 0 2 1 3 4)) ((.mk 1 2 3 4 5 6 0 7), (.mk 6 0 1 2 3 4 5 7)) ((.mk 2 3 4 5 6 1 7 0), (.mk 7 5 0 1 2 3 4 6)) ((.mk 5 3 4 7 6 1 0 2), (.mk 6 5 7 1 2 0 4 3)) ((.mk 6 3 4 5 0 7 1 2), (.mk 4 6 7 1 2 3 0 5)) ((.mk 2 3 4 6 5 1 7 0), (.mk 7 5 0 1 2 4 3 6)) ((.mk 7 1 4 2 3 6 5 0), (.mk 7 1 3 4 2 6 5 0))
private def stage1PermTbl_0_22 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 6 2 7 1 4 3 5 0), (.mk 7 3 1 5 4 6 0 2)) ((.mk 3 4 6 5 7 1 0 2), (.mk 6 5 7 0 1 3 2 4)) ((.mk 3 4 6 5 0 7 1 2), (.mk 4 6 7 0 1 3 2 5)) ((.mk 4 5 1 6 7 0 2 3), (.mk 5 2 6 7 0 1 3 4)) ((.mk 1 5 6 7 0 2 3 4), (.mk 4 0 5 6 7 1 2 3)) ((.mk 6 5 1 7 0 2 3 4), (.mk 4 2 5 6 7 1 0 3)) ((.mk 4 5 0 6 7 1 2 3), (.mk 2 5 6 7 0 1 3 4)) ((.mk 0 5 2 7 1 3 4 6), (.mk 0 4 2 5 6 1 7 3))
private def stage1PermTbl_0_23 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 5 4 1 6 7 0 2 3), (.mk 5 2 6 7 1 0 3 4)) ((.mk 4 3 6 5 0 7 1 2), (.mk 4 6 7 1 0 3 2 5)) ((.mk 4 3 6 5 7 1 0 2), (.mk 6 5 7 1 0 3 2 4)) ((.mk 5 6 7 1 2 4 3 0), (.mk 7 3 4 6 5 0 1 2)) ((.mk 5 0 2 7 1 3 4 6), (.mk 1 4 2 5 6 0 7 3)) ((.mk 5 4 0 6 7 1 2 3), (.mk 2 5 6 7 1 0 3 4)) ((.mk 5 6 1 7 0 2 3 4), (.mk 4 2 5 6 7 0 1 3)) ((.mk 5 1 6 7 0 2 3 4), (.mk 4 1 5 6 7 0 2 3))
private def stage1PermTbl_0_24 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 4 3 0 5 6 7 1), (.mk 3 7 0 2 1 4 5 6)) ((.mk 3 4 6 5 1 7 0 2), (.mk 6 4 7 0 1 3 2 5)) ((.mk 6 1 7 0 2 3 4 5), (.mk 3 1 4 5 6 7 0 2)) ((.mk 5 6 0 7 1 2 3 4), (.mk 2 4 5 6 7 0 1 3)) ((.mk 4 6 5 1 7 0 2 3), (.mk 5 3 6 7 0 2 1 4)) ((.mk 6 4 5 0 7 1 2 3), (.mk 3 5 6 7 1 2 0 4)) ((.mk 5 6 7 1 0 2 3 4), (.mk 4 3 5 6 7 0 1 2)) ((.mk 5 2 0 7 1 4 3 6), (.mk 2 4 1 6 5 0 7 3))
private def stage1PermTbl_0_25 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 6 4 5 1 7 0 2 3), (.mk 5 3 6 7 1 2 0 4)) ((.mk 4 6 5 0 7 1 2 3), (.mk 3 5 6 7 0 2 1 4)) ((.mk 6 5 7 1 0 2 3 4), (.mk 4 3 5 6 7 1 0 2)) ((.mk 5 2 0 7 1 3 4 6), (.mk 2 4 1 5 6 0 7 3)) ((.mk 4 2 3 0 5 6 7 1), (.mk 3 7 1 2 0 4 5 6)) ((.mk 4 3 6 5 1 7 0 2), (.mk 6 4 7 1 0 3 2 5)) ((.mk 1 6 7 0 2 3 4 5), (.mk 3 0 4 5 6 7 1 2)) ((.mk 6 5 0 7 1 2 3 4), (.mk 2 4 5 6 7 1 0 3))
private def stage1PermTbl_0_26 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 2 1 3 4 6 5 0 7), (.mk 6 1 0 2 3 5 4 7)) ((.mk 3 2 4 5 1 6 7 0), (.mk 7 4 1 0 2 3 5 6)) ((.mk 6 0 7 1 2 3 4 5), (.mk 1 3 4 5 6 7 0 2)) ((.mk 2 0 7 1 4 3 6 5), (.mk 1 3 0 5 4 7 6 2)) ((.mk 7 2 1 4 3 5 0 6), (.mk 6 2 1 4 3 5 7 0)) ((.mk 2 4 3 6 5 7 1 0), (.mk 7 6 0 2 1 4 3 5)) ((.mk 7 3 4 5 6 0 1 2), (.mk 5 6 7 1 2 3 4 0)) ((.mk 5 0 6 7 1 2 3 4), (.mk 1 4 5 6 7 0 2 3))
private def stage1PermTbl_0_27 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 2 3 6 5 7 1 0), (.mk 7 6 1 2 0 4 3 5)) ((.mk 2 7 1 4 3 5 0 6), (.mk 6 2 0 4 3 5 7 1)) ((.mk 0 5 6 7 1 2 3 4), (.mk 0 4 5 6 7 1 2 3)) ((.mk 3 7 4 5 6 0 1 2), (.mk 5 6 7 0 2 3 4 1)) ((.mk 2 3 4 5 1 6 7 0), (.mk 7 4 0 1 2 3 5 6)) ((.mk 1 2 3 4 6 5 0 7), (.mk 6 0 1 2 3 5 4 7)) ((.mk 0 2 7 1 4 3 6 5), (.mk 0 3 1 5 4 7 6 2)) ((.mk 0 6 7 1 2 3 4 5), (.mk 0 3 4 5 6 7 1 2))
private def stage1PermTbl_0_28 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 6 2 7 1 4 3 0 5), (.mk 6 3 1 5 4 7 0 2)) ((.mk 7 1 0 2 3 4 5 6), (.mk 2 1 3 4 5 6 7 0)) ((.mk 2 3 5 4 1 6 7 0), (.mk 7 4 0 1 3 2 5 6)) ((.mk 1 2 4 3 6 5 0 7), (.mk 6 0 1 3 2 5 4 7)) ((.mk 2 6 3 4 5 7 0 1), (.mk 6 7 0 2 3 4 1 5)) ((.mk 1 5 6 7 0 2 3 4), (.mk 4 0 5 6 7 1 2 3)) ((.mk 2 7 1 4 3 0 5 6), (.mk 5 2 0 4 3 6 7 1)) ((.mk 3 7 4 5 6 1 0 2), (.mk 6 5 7 0 2 3 4 1))
private def stage1PermTbl_0_29 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 7 2 1 4 3 0 5 6), (.mk 5 2 1 4 3 6 7 0)) ((.mk 0 2 3 4 5 6 1 7), (.mk 0 6 1 2 3 4 5 7)) ((.mk 2 4 3 6 5 1 7 0), (.mk 7 5 0 2 1 4 3 6)) ((.mk 5 1 6 7 0 2 3 4), (.mk 4 1 5 6 7 0 2 3)) ((.mk 3 2 5 4 1 6 7 0), (.mk 7 4 1 0 3 2 5 6)) ((.mk 2 1 4 3 6 5 0 7), (.mk 6 1 0 3 2 5 4 7)) ((.mk 5 6 7 2 1 4 3 0), (.mk 7 4 3 6 5 0 1 2)) ((.mk 1 7 0 2 3 4 5 6), (.mk 2 0 3 4 5 6 7 1))
private def stage1PermTbl_0_30 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 7 1 2 3 4 5 6), (.mk 0 2 3 4 5 6 7 1)) ((.mk 7 0 2 3 4 5 6 1), (.mk 1 7 2 3 4 5 6 0)) ((.mk 4 3 5 6 1 7 0 2), (.mk 6 4 7 1 0 2 3 5)) ((.mk 7 2 1 3 6 4 5 0), (.mk 7 2 1 3 5 6 4 0)) ((.mk 6 5 1 7 0 2 3 4), (.mk 4 2 5 6 7 1 0 3)) ((.mk 7 4 1 2 3 5 6 0), (.mk 7 2 3 4 1 5 6 0)) ((.mk 3 4 5 6 1 7 0 2), (.mk 6 4 7 0 1 2 3 5)) ((.mk 3 4 5 1 6 7 0 2), (.mk 6 3 7 0 1 2 4 5))
private def stage1PermTbl_0_31 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 4 3 5 1 6 7 0 2), (.mk 6 3 7 1 0 2 4 5)) ((.mk 3 4 5 1 6 7 0 2), (.mk 6 3 7 0 1 2 4 5)) ((.mk 7 4 1 2 3 6 5 0), (.mk 7 2 3 4 1 6 5 0)) ((.mk 5 6 1 7 0 2 3 4), (.mk 4 2 5 6 7 0 1 3)) ((.mk 0 2 7 1 3 4 5 6), (.mk 0 3 1 4 5 6 7 2)) ((.mk 3 4 5 6 1 7 0 2), (.mk 6 4 7 0 1 2 3 5)) ((.mk 0 7 2 3 4 5 6 1), (.mk 0 7 2 3 4 5 6 1)) ((.mk 7 0 1 2 3 4 5 6), (.mk 1 2 3 4 5 6 7 0))
private def stage1PermTbl_d1 : Oct (Oct Nat × Oct Nat) := emptyOct (((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)))
private def stage1PermTbl_d2 : Oct2 (Oct Nat × Oct Nat) := emptyOct stage1PermTbl_d1
private def stage1PermTbl_1_0 : Oct2 (Oct Nat × Oct Nat) := .mk stage1PermTbl_0_0 stage1PermTbl_0_1 stage1PermTbl_0_2 stage1PermTbl_0_3 stage1PermTbl_0_4 stage1PermTbl_0_5 stage1PermTbl_0_6 stage1PermTbl_0_7
private def stage1PermTbl_1_1 : Oct2 (Oct Nat × Oct Nat) := .mk stage1PermTbl_0_8 stage1PermTbl_0_9 stage1PermTbl_0_10 stage1PermTbl_0_11 stage1PermTbl_0_12 stage1PermTbl_0_13 stage1PermTbl_0_14 stage1PermTbl_0_15
private def stage1PermTbl_1_2 : Oct2 (Oct Nat × Oct Nat) := .mk stage1PermTbl_0_16 stage1PermTbl_0_17 stage1PermTbl_0_18 stage1PermTbl_0_19 stage1PermTbl_0_20 stage1PermTbl_0_21 stage1PermTbl_0_22 stage1PermTbl_0_23
private def stage1PermTbl_1_3 : Oct2 (Oct Nat × Oct Nat) := .mk stage1PermTbl_0_24 stage1PermTbl_0_25 stage1PermTbl_0_26 stage1PermTbl_0_27 stage1PermTbl_0_28 stage1PermTbl_0_29 stage1PermTbl_0_30 stage1PermTbl_0_31
def stage1PermTbl : Oct3 (Oct Nat × Oct Nat) := .mk stage1PermTbl_1_0 stage1PermTbl_1_1 stage1PermTbl_1_2 stage1PermTbl_1_3 stage1PermTbl_d2 stage1PermTbl_d2 stage1PermTbl_d2 stage1PermTbl_d2

def stage1Rep (r : Nat) : Nat := get3 stage1RepTbl r
def stage1Perm (r : Nat) : Oct Nat × Oct Nat := get3 stage1PermTbl r

private def stage2OrbTbl_0_0_0 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_1 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_2 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_3 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_4 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_5 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_6 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_7 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_8 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_9 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_10 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_11 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_12 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_13 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_14 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_15 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_0_0_16 : Oct (Nat) := .mk 0 1 0 1 2 3 0 1
private def stage2OrbTbl_0_0_17 : Oct (Nat) := .mk 0 1 0 1 2 3 0 1
private def stage2OrbTbl_0_0_18 : Oct (Nat) := .mk 0 1 0 1 0 1 2 3
private def stage2OrbTbl_0_0_19 : Oct (Nat) := .mk 1 0 1 0 1 0 3 2
private def stage2OrbTbl_0_0_20 : Oct (Nat) := .mk 0 1 0 1 1 0 3 2
private def stage2OrbTbl_0_0_21 : Oct (Nat) := .mk 0 1 0 1 3 2 1 0
private def stage2OrbTbl_0_0_22 : Oct (Nat) := .mk 0 1 0 1 3 2 1 0
private def stage2OrbTbl_0_0_23 : Oct (Nat) := .mk 1 0 1 0 0 1 2 3
private def stage2OrbTbl_0_0_24 : Oct (Nat) := .mk 0 1 1 0 2 3 1 0
private def stage2OrbTbl_0_0_25 : Oct (Nat) := .mk 2 3 1 0 0 1 1 0
private def stage2OrbTbl_0_0_26 : Oct (Nat) := .mk 0 1 1 0 0 1 3 2
private def stage2OrbTbl_0_0_27 : Oct (Nat) := .mk 1 0 2 3 1 0 0 1
private def stage2OrbTbl_0_0_28 : Oct (Nat) := .mk 0 1 1 0 3 2 0 1
private def stage2OrbTbl_0_0_29 : Oct (Nat) := .mk 0 1 3 2 1 0 0 1
private def stage2OrbTbl_0_0_30 : Oct (Nat) := .mk 0 1 1 0 1 0 2 3
private def stage2OrbTbl_0_0_31 : Oct (Nat) := .mk 3 2 0 1 0 1 1 0
private def stage2OrbTbl_0_d1 : Oct (Nat) := emptyOct (0)
private def stage2OrbTbl_0_d2 : Oct2 (Nat) := emptyOct stage2OrbTbl_0_d1
private def stage2OrbTbl_0_1_0 : Oct2 (Nat) := .mk stage2OrbTbl_0_0_0 stage2OrbTbl_0_0_1 stage2OrbTbl_0_0_2 stage2OrbTbl_0_0_3 stage2OrbTbl_0_0_4 stage2OrbTbl_0_0_5 stage2OrbTbl_0_0_6 stage2OrbTbl_0_0_7
private def stage2OrbTbl_0_1_1 : Oct2 (Nat) := .mk stage2OrbTbl_0_0_8 stage2OrbTbl_0_0_9 stage2OrbTbl_0_0_10 stage2OrbTbl_0_0_11 stage2OrbTbl_0_0_12 stage2OrbTbl_0_0_13 stage2OrbTbl_0_0_14 stage2OrbTbl_0_0_15
private def stage2OrbTbl_0_1_2 : Oct2 (Nat) := .mk stage2OrbTbl_0_0_16 stage2OrbTbl_0_0_17 stage2OrbTbl_0_0_18 stage2OrbTbl_0_0_19 stage2OrbTbl_0_0_20 stage2OrbTbl_0_0_21 stage2OrbTbl_0_0_22 stage2OrbTbl_0_0_23
private def stage2OrbTbl_0_1_3 : Oct2 (Nat) := .mk stage2OrbTbl_0_0_24 stage2OrbTbl_0_0_25 stage2OrbTbl_0_0_26 stage2OrbTbl_0_0_27 stage2OrbTbl_0_0_28 stage2OrbTbl_0_0_29 stage2OrbTbl_0_0_30 stage2OrbTbl_0_0_31
def stage2OrbTbl_0 : Oct3 (Nat) := .mk stage2OrbTbl_0_1_0 stage2OrbTbl_0_1_1 stage2OrbTbl_0_1_2 stage2OrbTbl_0_1_3 stage2OrbTbl_0_d2 stage2OrbTbl_0_d2 stage2OrbTbl_0_d2 stage2OrbTbl_0_d2

private def stage2OrbTbl_1_0_0 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_1 : Oct (Nat) := .mk 4 4 4 4 4 4 4 4
private def stage2OrbTbl_1_0_2 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_3 : Oct (Nat) := .mk 5 5 5 5 5 5 5 5
private def stage2OrbTbl_1_0_4 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_5 : Oct (Nat) := .mk 4 4 4 4 5 5 5 5
private def stage2OrbTbl_1_0_6 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_7 : Oct (Nat) := .mk 5 5 5 5 4 4 4 4
private def stage2OrbTbl_1_0_8 : Oct (Nat) := .mk 4 4 5 5 4 4 5 5
private def stage2OrbTbl_1_0_9 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_10 : Oct (Nat) := .mk 4 4 5 5 4 4 5 5
private def stage2OrbTbl_1_0_11 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_12 : Oct (Nat) := .mk 4 4 5 5 5 5 4 4
private def stage2OrbTbl_1_0_13 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_14 : Oct (Nat) := .mk 4 4 5 5 5 5 4 4
private def stage2OrbTbl_1_0_15 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_16 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_17 : Oct (Nat) := .mk 4 5 4 5 6 7 4 5
private def stage2OrbTbl_1_0_18 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_19 : Oct (Nat) := .mk 5 4 5 4 5 4 7 6
private def stage2OrbTbl_1_0_20 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_21 : Oct (Nat) := .mk 4 5 4 5 7 6 5 4
private def stage2OrbTbl_1_0_22 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_23 : Oct (Nat) := .mk 5 4 5 4 4 5 6 7
private def stage2OrbTbl_1_0_24 : Oct (Nat) := .mk 4 5 5 4 6 7 5 4
private def stage2OrbTbl_1_0_25 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_26 : Oct (Nat) := .mk 4 5 5 4 4 5 7 6
private def stage2OrbTbl_1_0_27 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_28 : Oct (Nat) := .mk 4 5 5 4 7 6 4 5
private def stage2OrbTbl_1_0_29 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_0_30 : Oct (Nat) := .mk 4 5 5 4 5 4 6 7
private def stage2OrbTbl_1_0_31 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_1_d1 : Oct (Nat) := emptyOct (0)
private def stage2OrbTbl_1_d2 : Oct2 (Nat) := emptyOct stage2OrbTbl_1_d1
private def stage2OrbTbl_1_1_0 : Oct2 (Nat) := .mk stage2OrbTbl_1_0_0 stage2OrbTbl_1_0_1 stage2OrbTbl_1_0_2 stage2OrbTbl_1_0_3 stage2OrbTbl_1_0_4 stage2OrbTbl_1_0_5 stage2OrbTbl_1_0_6 stage2OrbTbl_1_0_7
private def stage2OrbTbl_1_1_1 : Oct2 (Nat) := .mk stage2OrbTbl_1_0_8 stage2OrbTbl_1_0_9 stage2OrbTbl_1_0_10 stage2OrbTbl_1_0_11 stage2OrbTbl_1_0_12 stage2OrbTbl_1_0_13 stage2OrbTbl_1_0_14 stage2OrbTbl_1_0_15
private def stage2OrbTbl_1_1_2 : Oct2 (Nat) := .mk stage2OrbTbl_1_0_16 stage2OrbTbl_1_0_17 stage2OrbTbl_1_0_18 stage2OrbTbl_1_0_19 stage2OrbTbl_1_0_20 stage2OrbTbl_1_0_21 stage2OrbTbl_1_0_22 stage2OrbTbl_1_0_23
private def stage2OrbTbl_1_1_3 : Oct2 (Nat) := .mk stage2OrbTbl_1_0_24 stage2OrbTbl_1_0_25 stage2OrbTbl_1_0_26 stage2OrbTbl_1_0_27 stage2OrbTbl_1_0_28 stage2OrbTbl_1_0_29 stage2OrbTbl_1_0_30 stage2OrbTbl_1_0_31
def stage2OrbTbl_1 : Oct3 (Nat) := .mk stage2OrbTbl_1_1_0 stage2OrbTbl_1_1_1 stage2OrbTbl_1_1_2 stage2OrbTbl_1_1_3 stage2OrbTbl_1_d2 stage2OrbTbl_1_d2 stage2OrbTbl_1_d2 stage2OrbTbl_1_d2

private def stage2OrbTbl_2_0_0 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_1 : Oct (Nat) := .mk 8 8 9 9 8 8 8 8
private def stage2OrbTbl_2_0_2 : Oct (Nat) := .mk 8 8 10 10 8 8 8 8
private def stage2OrbTbl_2_0_3 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_4 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_5 : Oct (Nat) := .mk 8 9 9 8 11 11 11 11
private def stage2OrbTbl_2_0_6 : Oct (Nat) := .mk 8 10 10 8 11 11 11 11
private def stage2OrbTbl_2_0_7 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_8 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_9 : Oct (Nat) := .mk 10 8 11 11 10 8 11 11
private def stage2OrbTbl_2_0_10 : Oct (Nat) := .mk 9 8 11 11 9 8 11 11
private def stage2OrbTbl_2_0_11 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_12 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_13 : Oct (Nat) := .mk 8 10 11 11 11 11 8 10
private def stage2OrbTbl_2_0_14 : Oct (Nat) := .mk 8 9 11 11 11 11 8 9
private def stage2OrbTbl_2_0_15 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_16 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_17 : Oct (Nat) := .mk 8 11 8 11 10 11 9 11
private def stage2OrbTbl_2_0_18 : Oct (Nat) := .mk 8 11 8 11 9 11 10 11
private def stage2OrbTbl_2_0_19 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_20 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_21 : Oct (Nat) := .mk 8 11 8 11 11 12 11 8
private def stage2OrbTbl_2_0_22 : Oct (Nat) := .mk 8 11 8 11 11 12 11 8
private def stage2OrbTbl_2_0_23 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_24 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_25 : Oct (Nat) := .mk 10 11 11 8 8 11 11 9
private def stage2OrbTbl_2_0_26 : Oct (Nat) := .mk 9 11 11 8 8 11 11 10
private def stage2OrbTbl_2_0_27 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_28 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_0_29 : Oct (Nat) := .mk 8 11 11 10 11 8 9 11
private def stage2OrbTbl_2_0_30 : Oct (Nat) := .mk 8 11 11 9 11 8 10 11
private def stage2OrbTbl_2_0_31 : Oct (Nat) := .mk 0 0 0 0 0 0 0 0
private def stage2OrbTbl_2_d1 : Oct (Nat) := emptyOct (0)
private def stage2OrbTbl_2_d2 : Oct2 (Nat) := emptyOct stage2OrbTbl_2_d1
private def stage2OrbTbl_2_1_0 : Oct2 (Nat) := .mk stage2OrbTbl_2_0_0 stage2OrbTbl_2_0_1 stage2OrbTbl_2_0_2 stage2OrbTbl_2_0_3 stage2OrbTbl_2_0_4 stage2OrbTbl_2_0_5 stage2OrbTbl_2_0_6 stage2OrbTbl_2_0_7
private def stage2OrbTbl_2_1_1 : Oct2 (Nat) := .mk stage2OrbTbl_2_0_8 stage2OrbTbl_2_0_9 stage2OrbTbl_2_0_10 stage2OrbTbl_2_0_11 stage2OrbTbl_2_0_12 stage2OrbTbl_2_0_13 stage2OrbTbl_2_0_14 stage2OrbTbl_2_0_15
private def stage2OrbTbl_2_1_2 : Oct2 (Nat) := .mk stage2OrbTbl_2_0_16 stage2OrbTbl_2_0_17 stage2OrbTbl_2_0_18 stage2OrbTbl_2_0_19 stage2OrbTbl_2_0_20 stage2OrbTbl_2_0_21 stage2OrbTbl_2_0_22 stage2OrbTbl_2_0_23
private def stage2OrbTbl_2_1_3 : Oct2 (Nat) := .mk stage2OrbTbl_2_0_24 stage2OrbTbl_2_0_25 stage2OrbTbl_2_0_26 stage2OrbTbl_2_0_27 stage2OrbTbl_2_0_28 stage2OrbTbl_2_0_29 stage2OrbTbl_2_0_30 stage2OrbTbl_2_0_31
def stage2OrbTbl_2 : Oct3 (Nat) := .mk stage2OrbTbl_2_1_0 stage2OrbTbl_2_1_1 stage2OrbTbl_2_1_2 stage2OrbTbl_2_1_3 stage2OrbTbl_2_d2 stage2OrbTbl_2_d2 stage2OrbTbl_2_d2 stage2OrbTbl_2_d2

private def stage2PermTbl_0_0_0 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_1 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_2 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_3 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_4 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_5 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_6 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_7 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_8 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_9 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_10 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_11 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_12 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_13 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_14 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_15 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_0_0_16 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 5 4 7 6 2 3), (.mk 0 1 6 7 3 2 5 4)) ((.mk 0 1 5 4 7 6 2 3), (.mk 0 1 6 7 3 2 5 4)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 6 7 3 2 5 4), (.mk 0 1 5 4 7 6 2 3)) ((.mk 0 1 6 7 3 2 5 4), (.mk 0 1 5 4 7 6 2 3))
private def stage2PermTbl_0_0_17 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 4 5 2 3 7 6), (.mk 0 1 4 5 2 3 7 6)) ((.mk 0 1 4 5 2 3 7 6), (.mk 0 1 4 5 2 3 7 6)) ((.mk 0 1 3 2 6 7 4 5), (.mk 0 1 3 2 6 7 4 5)) ((.mk 0 1 3 2 6 7 4 5), (.mk 0 1 3 2 6 7 4 5)) ((.mk 0 1 3 2 6 7 4 5), (.mk 0 1 3 2 6 7 4 5)) ((.mk 0 1 3 2 6 7 4 5), (.mk 0 1 3 2 6 7 4 5)) ((.mk 0 1 7 6 5 4 3 2), (.mk 0 1 7 6 5 4 3 2)) ((.mk 0 1 7 6 5 4 3 2), (.mk 0 1 7 6 5 4 3 2))
private def stage2PermTbl_0_0_18 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 5 4 3 2 6 7), (.mk 0 1 5 4 3 2 6 7)) ((.mk 0 1 5 4 3 2 6 7), (.mk 0 1 5 4 3 2 6 7)) ((.mk 0 1 6 7 4 5 2 3), (.mk 0 1 6 7 4 5 2 3)) ((.mk 0 1 6 7 4 5 2 3), (.mk 0 1 6 7 4 5 2 3)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4))
private def stage2PermTbl_0_0_19 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 4 5 6 7 3 2), (.mk 0 1 7 6 2 3 4 5)) ((.mk 0 1 4 5 6 7 3 2), (.mk 0 1 7 6 2 3 4 5)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 1 7 6 2 3 4 5), (.mk 0 1 4 5 6 7 3 2)) ((.mk 0 1 7 6 2 3 4 5), (.mk 0 1 4 5 6 7 3 2)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6))
private def stage2PermTbl_0_0_20 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 5 4 2 3 7 6), (.mk 0 1 4 5 3 2 7 6)) ((.mk 0 1 5 4 2 3 7 6), (.mk 0 1 4 5 3 2 7 6)) ((.mk 0 1 6 7 5 4 3 2), (.mk 0 1 7 6 5 4 2 3)) ((.mk 0 1 6 7 5 4 3 2), (.mk 0 1 7 6 5 4 2 3)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5))
private def stage2PermTbl_0_0_21 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 3 2 4 5 6 7), (.mk 0 1 3 2 4 5 6 7)) ((.mk 0 1 3 2 4 5 6 7), (.mk 0 1 3 2 4 5 6 7)) ((.mk 0 1 4 5 7 6 2 3), (.mk 0 1 6 7 2 3 5 4)) ((.mk 0 1 4 5 7 6 2 3), (.mk 0 1 6 7 2 3 5 4)) ((.mk 0 1 3 2 4 5 6 7), (.mk 0 1 3 2 4 5 6 7)) ((.mk 0 1 3 2 4 5 6 7), (.mk 0 1 3 2 4 5 6 7)) ((.mk 0 1 7 6 3 2 5 4), (.mk 0 1 5 4 7 6 3 2)) ((.mk 0 1 7 6 3 2 5 4), (.mk 0 1 5 4 7 6 3 2))
private def stage2PermTbl_0_0_22 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 5 4 6 7 3 2), (.mk 0 1 7 6 3 2 4 5)) ((.mk 0 1 5 4 6 7 3 2), (.mk 0 1 7 6 3 2 4 5)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 6 7 2 3 4 5), (.mk 0 1 4 5 6 7 2 3)) ((.mk 0 1 6 7 2 3 4 5), (.mk 0 1 4 5 6 7 2 3))
private def stage2PermTbl_0_0_23 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 3 2 7 6 5 4), (.mk 0 1 3 2 7 6 5 4)) ((.mk 0 1 3 2 7 6 5 4), (.mk 0 1 3 2 7 6 5 4)) ((.mk 0 1 4 5 3 2 6 7), (.mk 0 1 5 4 2 3 6 7)) ((.mk 0 1 4 5 3 2 6 7), (.mk 0 1 5 4 2 3 6 7)) ((.mk 0 1 7 6 4 5 2 3), (.mk 0 1 6 7 4 5 3 2)) ((.mk 0 1 7 6 4 5 2 3), (.mk 0 1 6 7 4 5 3 2)) ((.mk 0 1 3 2 7 6 5 4), (.mk 0 1 3 2 7 6 5 4)) ((.mk 0 1 3 2 7 6 5 4), (.mk 0 1 3 2 7 6 5 4))
private def stage2PermTbl_0_0_24 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 7 6), (.mk 0 1 2 3 4 5 7 6)) ((.mk 0 1 2 3 4 5 7 6), (.mk 0 1 2 3 4 5 7 6)) ((.mk 0 1 5 4 7 6 3 2), (.mk 0 1 7 6 3 2 5 4)) ((.mk 0 1 5 4 7 6 3 2), (.mk 0 1 7 6 3 2 5 4)) ((.mk 0 1 2 3 4 5 7 6), (.mk 0 1 2 3 4 5 7 6)) ((.mk 0 1 2 3 4 5 7 6), (.mk 0 1 2 3 4 5 7 6)) ((.mk 0 1 6 7 3 2 4 5), (.mk 0 1 5 4 6 7 2 3)) ((.mk 0 1 6 7 3 2 4 5), (.mk 0 1 5 4 6 7 2 3))
private def stage2PermTbl_0_0_25 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 7 6 5 4 2 3), (.mk 0 1 6 7 5 4 3 2)) ((.mk 0 1 7 6 5 4 2 3), (.mk 0 1 6 7 5 4 3 2)) ((.mk 0 1 4 5 2 3 6 7), (.mk 0 1 4 5 2 3 6 7)) ((.mk 0 1 4 5 2 3 6 7), (.mk 0 1 4 5 2 3 6 7)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5))
private def stage2PermTbl_0_0_26 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 7 6 4 5), (.mk 0 1 2 3 6 7 5 4)) ((.mk 0 1 2 3 7 6 4 5), (.mk 0 1 2 3 6 7 5 4)) ((.mk 0 1 5 4 3 2 7 6), (.mk 0 1 5 4 3 2 7 6)) ((.mk 0 1 5 4 3 2 7 6), (.mk 0 1 5 4 3 2 7 6)) ((.mk 0 1 6 7 4 5 3 2), (.mk 0 1 7 6 4 5 2 3)) ((.mk 0 1 6 7 4 5 3 2), (.mk 0 1 7 6 4 5 2 3)) ((.mk 0 1 2 3 7 6 4 5), (.mk 0 1 2 3 6 7 5 4)) ((.mk 0 1 2 3 7 6 4 5), (.mk 0 1 2 3 6 7 5 4))
private def stage2PermTbl_0_0_27 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 7 6 2 3 5 4), (.mk 0 1 4 5 7 6 3 2)) ((.mk 0 1 7 6 2 3 5 4), (.mk 0 1 4 5 7 6 3 2)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 4 5 6 7 2 3), (.mk 0 1 6 7 2 3 4 5)) ((.mk 0 1 4 5 6 7 2 3), (.mk 0 1 6 7 2 3 4 5)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7))
private def stage2PermTbl_0_0_28 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 5 4 6 7), (.mk 0 1 2 3 5 4 6 7)) ((.mk 0 1 2 3 5 4 6 7), (.mk 0 1 2 3 5 4 6 7)) ((.mk 0 1 5 4 6 7 2 3), (.mk 0 1 6 7 3 2 4 5)) ((.mk 0 1 5 4 6 7 2 3), (.mk 0 1 6 7 3 2 4 5)) ((.mk 0 1 2 3 5 4 6 7), (.mk 0 1 2 3 5 4 6 7)) ((.mk 0 1 2 3 5 4 6 7), (.mk 0 1 2 3 5 4 6 7)) ((.mk 0 1 6 7 2 3 5 4), (.mk 0 1 4 5 7 6 2 3)) ((.mk 0 1 6 7 2 3 5 4), (.mk 0 1 4 5 7 6 2 3))
private def stage2PermTbl_0_0_29 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 7 6 4 5 3 2), (.mk 0 1 7 6 4 5 3 2)) ((.mk 0 1 7 6 4 5 3 2), (.mk 0 1 7 6 4 5 3 2)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 4 5 3 2 7 6), (.mk 0 1 5 4 2 3 7 6)) ((.mk 0 1 4 5 3 2 7 6), (.mk 0 1 5 4 2 3 7 6))
private def stage2PermTbl_0_0_30 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 6 7 5 4), (.mk 0 1 2 3 7 6 4 5)) ((.mk 0 1 2 3 6 7 5 4), (.mk 0 1 2 3 7 6 4 5)) ((.mk 0 1 5 4 2 3 6 7), (.mk 0 1 4 5 3 2 6 7)) ((.mk 0 1 5 4 2 3 6 7), (.mk 0 1 4 5 3 2 6 7)) ((.mk 0 1 6 7 5 4 2 3), (.mk 0 1 6 7 5 4 2 3)) ((.mk 0 1 6 7 5 4 2 3), (.mk 0 1 6 7 5 4 2 3)) ((.mk 0 1 2 3 6 7 5 4), (.mk 0 1 2 3 7 6 4 5)) ((.mk 0 1 2 3 6 7 5 4), (.mk 0 1 2 3 7 6 4 5))
private def stage2PermTbl_0_0_31 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 7 6 3 2 4 5), (.mk 0 1 5 4 6 7 3 2)) ((.mk 0 1 7 6 3 2 4 5), (.mk 0 1 5 4 6 7 3 2)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 4 5 7 6 3 2), (.mk 0 1 7 6 2 3 5 4)) ((.mk 0 1 4 5 7 6 3 2), (.mk 0 1 7 6 2 3 5 4))
private def stage2PermTbl_0_d1 : Oct (Oct Nat × Oct Nat) := emptyOct (((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)))
private def stage2PermTbl_0_d2 : Oct2 (Oct Nat × Oct Nat) := emptyOct stage2PermTbl_0_d1
private def stage2PermTbl_0_1_0 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_0_0_0 stage2PermTbl_0_0_1 stage2PermTbl_0_0_2 stage2PermTbl_0_0_3 stage2PermTbl_0_0_4 stage2PermTbl_0_0_5 stage2PermTbl_0_0_6 stage2PermTbl_0_0_7
private def stage2PermTbl_0_1_1 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_0_0_8 stage2PermTbl_0_0_9 stage2PermTbl_0_0_10 stage2PermTbl_0_0_11 stage2PermTbl_0_0_12 stage2PermTbl_0_0_13 stage2PermTbl_0_0_14 stage2PermTbl_0_0_15
private def stage2PermTbl_0_1_2 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_0_0_16 stage2PermTbl_0_0_17 stage2PermTbl_0_0_18 stage2PermTbl_0_0_19 stage2PermTbl_0_0_20 stage2PermTbl_0_0_21 stage2PermTbl_0_0_22 stage2PermTbl_0_0_23
private def stage2PermTbl_0_1_3 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_0_0_24 stage2PermTbl_0_0_25 stage2PermTbl_0_0_26 stage2PermTbl_0_0_27 stage2PermTbl_0_0_28 stage2PermTbl_0_0_29 stage2PermTbl_0_0_30 stage2PermTbl_0_0_31
def stage2PermTbl_0 : Oct3 (Oct Nat × Oct Nat) := .mk stage2PermTbl_0_1_0 stage2PermTbl_0_1_1 stage2PermTbl_0_1_2 stage2PermTbl_0_1_3 stage2PermTbl_0_d2 stage2PermTbl_0_d2 stage2PermTbl_0_d2 stage2PermTbl_0_d2

private def stage2PermTbl_1_0_0 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_1 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6))
private def stage2PermTbl_1_0_2 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_3 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4))
private def stage2PermTbl_1_0_4 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_5 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 5 7 4 6 1 3), (.mk 0 6 1 7 4 2 5 3)) ((.mk 0 2 5 7 3 1 6 4), (.mk 0 5 1 4 7 2 6 3)) ((.mk 0 2 5 7 1 3 4 6), (.mk 0 4 1 5 6 2 7 3)) ((.mk 0 2 5 7 6 4 3 1), (.mk 0 7 1 6 5 2 4 3)) ((.mk 0 2 5 7 4 6 1 3), (.mk 0 6 1 7 4 2 5 3)) ((.mk 0 2 5 7 1 3 4 6), (.mk 0 4 1 5 6 2 7 3)) ((.mk 0 2 5 7 6 4 3 1), (.mk 0 7 1 6 5 2 4 3)) ((.mk 0 2 5 7 3 1 6 4), (.mk 0 5 1 4 7 2 6 3))
private def stage2PermTbl_1_0_6 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_7 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 7 5 1 3 6 4), (.mk 0 4 1 5 7 3 6 2)) ((.mk 0 2 7 5 4 6 3 1), (.mk 0 7 1 6 4 3 5 2)) ((.mk 0 2 7 5 6 4 1 3), (.mk 0 6 1 7 5 3 4 2)) ((.mk 0 2 7 5 3 1 4 6), (.mk 0 5 1 4 6 3 7 2)) ((.mk 0 2 7 5 4 6 3 1), (.mk 0 7 1 6 4 3 5 2)) ((.mk 0 2 7 5 3 1 4 6), (.mk 0 5 1 4 6 3 7 2)) ((.mk 0 2 7 5 6 4 1 3), (.mk 0 6 1 7 5 3 4 2)) ((.mk 0 2 7 5 1 3 6 4), (.mk 0 4 1 5 7 3 6 2))
private def stage2PermTbl_1_0_8 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 3 4 6 5 7), (.mk 0 2 1 3 4 6 5 7)) ((.mk 0 2 6 4 3 1 5 7), (.mk 0 5 1 4 3 6 2 7)) ((.mk 0 2 1 3 4 6 5 7), (.mk 0 2 1 3 4 6 5 7)) ((.mk 0 2 4 6 1 3 5 7), (.mk 0 4 1 5 2 6 3 7)) ((.mk 0 2 4 6 1 3 5 7), (.mk 0 4 1 5 2 6 3 7)) ((.mk 0 2 3 1 6 4 5 7), (.mk 0 3 1 2 5 6 4 7)) ((.mk 0 2 3 1 6 4 5 7), (.mk 0 3 1 2 5 6 4 7)) ((.mk 0 2 6 4 3 1 5 7), (.mk 0 5 1 4 3 6 2 7))
private def stage2PermTbl_1_0_9 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_10 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 3 6 4 7 5), (.mk 0 2 1 3 5 7 4 6)) ((.mk 0 2 6 4 1 3 7 5), (.mk 0 4 1 5 3 7 2 6)) ((.mk 0 2 1 3 6 4 7 5), (.mk 0 2 1 3 5 7 4 6)) ((.mk 0 2 4 6 3 1 7 5), (.mk 0 5 1 4 2 7 3 6)) ((.mk 0 2 3 1 4 6 7 5), (.mk 0 3 1 2 4 7 5 6)) ((.mk 0 2 4 6 3 1 7 5), (.mk 0 5 1 4 2 7 3 6)) ((.mk 0 2 6 4 1 3 7 5), (.mk 0 4 1 5 3 7 2 6)) ((.mk 0 2 3 1 4 6 7 5), (.mk 0 3 1 2 4 7 5 6))
private def stage2PermTbl_1_0_11 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_12 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 3 7 5 6 4), (.mk 0 2 1 3 7 5 6 4)) ((.mk 0 2 6 4 7 5 1 3), (.mk 0 6 1 7 3 5 2 4)) ((.mk 0 2 1 3 7 5 6 4), (.mk 0 2 1 3 7 5 6 4)) ((.mk 0 2 4 6 7 5 3 1), (.mk 0 7 1 6 2 5 3 4)) ((.mk 0 2 3 1 7 5 4 6), (.mk 0 3 1 2 6 5 7 4)) ((.mk 0 2 6 4 7 5 1 3), (.mk 0 6 1 7 3 5 2 4)) ((.mk 0 2 4 6 7 5 3 1), (.mk 0 7 1 6 2 5 3 4)) ((.mk 0 2 3 1 7 5 4 6), (.mk 0 3 1 2 6 5 7 4))
private def stage2PermTbl_1_0_13 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_14 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 3 5 7 4 6), (.mk 0 2 1 3 6 4 7 5)) ((.mk 0 2 6 4 5 7 3 1), (.mk 0 7 1 6 3 4 2 5)) ((.mk 0 2 1 3 5 7 4 6), (.mk 0 2 1 3 6 4 7 5)) ((.mk 0 2 4 6 5 7 1 3), (.mk 0 6 1 7 2 4 3 5)) ((.mk 0 2 6 4 5 7 3 1), (.mk 0 7 1 6 3 4 2 5)) ((.mk 0 2 3 1 5 7 6 4), (.mk 0 3 1 2 7 4 6 5)) ((.mk 0 2 3 1 5 7 6 4), (.mk 0 3 1 2 7 4 6 5)) ((.mk 0 2 4 6 5 7 1 3), (.mk 0 6 1 7 2 4 3 5))
private def stage2PermTbl_1_0_15 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_16 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_17 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 6 5 1 2 7 4), (.mk 0 4 5 1 7 3 2 6)) ((.mk 0 3 2 1 7 4 5 6), (.mk 0 3 2 1 5 6 7 4)) ((.mk 0 3 2 1 4 7 6 5), (.mk 0 3 2 1 4 7 6 5)) ((.mk 0 3 4 7 6 5 2 1), (.mk 0 7 6 1 2 5 4 3)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 3 7 4 5 6 2 1), (.mk 0 7 6 1 3 4 5 2)) ((.mk 0 3 5 6 1 2 4 7), (.mk 0 4 5 1 6 2 3 7))
private def stage2PermTbl_1_0_18 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_19 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 2 1 6 5 4 7), (.mk 0 3 2 1 6 5 4 7)) ((.mk 0 3 6 5 4 7 2 1), (.mk 0 7 6 1 4 3 2 5)) ((.mk 0 3 4 7 1 2 5 6), (.mk 0 4 5 1 2 6 7 3)) ((.mk 0 3 2 1 5 6 7 4), (.mk 0 3 2 1 7 4 5 6)) ((.mk 0 3 5 6 7 4 2 1), (.mk 0 7 6 1 5 2 3 4)) ((.mk 0 3 7 4 1 2 6 5), (.mk 0 4 5 1 3 7 6 2)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4)) ((.mk 0 1 2 3 7 6 5 4), (.mk 0 1 2 3 7 6 5 4))
private def stage2PermTbl_1_0_20 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_21 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 2 1 6 5 4 7), (.mk 0 3 2 1 6 5 4 7)) ((.mk 0 3 4 7 2 1 6 5), (.mk 0 5 4 1 2 7 6 3)) ((.mk 0 3 6 5 7 4 1 2), (.mk 0 6 7 1 5 3 2 4)) ((.mk 0 3 2 1 5 6 7 4), (.mk 0 3 2 1 7 4 5 6)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 1 2 3 6 7 4 5), (.mk 0 1 2 3 6 7 4 5)) ((.mk 0 3 5 6 4 7 1 2), (.mk 0 6 7 1 4 2 3 5)) ((.mk 0 3 7 4 2 1 5 6), (.mk 0 5 4 1 3 6 7 2))
private def stage2PermTbl_1_0_22 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_23 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 4 7 5 6 1 2), (.mk 0 6 7 1 2 4 5 3)) ((.mk 0 3 2 1 7 4 5 6), (.mk 0 3 2 1 5 6 7 4)) ((.mk 0 3 2 1 4 7 6 5), (.mk 0 3 2 1 4 7 6 5)) ((.mk 0 3 6 5 2 1 4 7), (.mk 0 5 4 1 6 3 2 7)) ((.mk 0 3 7 4 6 5 1 2), (.mk 0 6 7 1 3 5 4 2)) ((.mk 0 3 5 6 2 1 7 4), (.mk 0 5 4 1 7 2 3 6)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6)) ((.mk 0 1 2 3 5 4 7 6), (.mk 0 1 2 3 5 4 7 6))
private def stage2PermTbl_1_0_24 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 2 6 5 7 4), (.mk 0 2 3 1 7 5 4 6)) ((.mk 0 3 7 4 2 1 5 6), (.mk 0 5 4 1 3 6 7 2)) ((.mk 0 3 1 2 5 6 4 7), (.mk 0 2 3 1 6 4 5 7)) ((.mk 0 3 5 6 7 4 2 1), (.mk 0 7 6 1 5 2 3 4)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 1 3 2 6 7 5 4), (.mk 0 1 3 2 7 6 4 5)) ((.mk 0 3 6 5 4 7 2 1), (.mk 0 7 6 1 4 3 2 5)) ((.mk 0 3 4 7 2 1 6 5), (.mk 0 5 4 1 2 7 6 3))
private def stage2PermTbl_1_0_25 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_26 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 2 7 4 6 5), (.mk 0 2 3 1 5 7 6 4)) ((.mk 0 3 7 4 5 6 2 1), (.mk 0 7 6 1 3 4 5 2)) ((.mk 0 3 1 2 4 7 5 6), (.mk 0 2 3 1 4 6 7 5)) ((.mk 0 3 5 6 2 1 7 4), (.mk 0 5 4 1 7 2 3 6)) ((.mk 0 3 4 7 6 5 2 1), (.mk 0 7 6 1 2 5 4 3)) ((.mk 0 3 6 5 2 1 4 7), (.mk 0 5 4 1 6 3 2 7)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7)) ((.mk 0 1 3 2 5 4 6 7), (.mk 0 1 3 2 5 4 6 7))
private def stage2PermTbl_1_0_27 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_28 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 2 5 6 4 7), (.mk 0 2 3 1 6 4 5 7)) ((.mk 0 3 7 4 1 2 6 5), (.mk 0 4 5 1 3 7 6 2)) ((.mk 0 3 1 2 6 5 7 4), (.mk 0 2 3 1 7 5 4 6)) ((.mk 0 3 5 6 4 7 1 2), (.mk 0 6 7 1 4 2 3 5)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 1 3 2 7 6 4 5), (.mk 0 1 3 2 6 7 5 4)) ((.mk 0 3 4 7 1 2 5 6), (.mk 0 4 5 1 2 6 7 3)) ((.mk 0 3 6 5 7 4 1 2), (.mk 0 6 7 1 5 3 2 4))
private def stage2PermTbl_1_0_29 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_0_30 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 2 4 7 5 6), (.mk 0 2 3 1 4 6 7 5)) ((.mk 0 3 7 4 6 5 1 2), (.mk 0 6 7 1 3 5 4 2)) ((.mk 0 3 1 2 7 4 6 5), (.mk 0 2 3 1 5 7 6 4)) ((.mk 0 3 5 6 1 2 4 7), (.mk 0 4 5 1 6 2 3 7)) ((.mk 0 3 6 5 1 2 7 4), (.mk 0 4 5 1 7 3 2 6)) ((.mk 0 3 4 7 5 6 1 2), (.mk 0 6 7 1 2 4 5 3)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6)) ((.mk 0 1 3 2 4 5 7 6), (.mk 0 1 3 2 4 5 7 6))
private def stage2PermTbl_1_0_31 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_1_d1 : Oct (Oct Nat × Oct Nat) := emptyOct (((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)))
private def stage2PermTbl_1_d2 : Oct2 (Oct Nat × Oct Nat) := emptyOct stage2PermTbl_1_d1
private def stage2PermTbl_1_1_0 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_1_0_0 stage2PermTbl_1_0_1 stage2PermTbl_1_0_2 stage2PermTbl_1_0_3 stage2PermTbl_1_0_4 stage2PermTbl_1_0_5 stage2PermTbl_1_0_6 stage2PermTbl_1_0_7
private def stage2PermTbl_1_1_1 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_1_0_8 stage2PermTbl_1_0_9 stage2PermTbl_1_0_10 stage2PermTbl_1_0_11 stage2PermTbl_1_0_12 stage2PermTbl_1_0_13 stage2PermTbl_1_0_14 stage2PermTbl_1_0_15
private def stage2PermTbl_1_1_2 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_1_0_16 stage2PermTbl_1_0_17 stage2PermTbl_1_0_18 stage2PermTbl_1_0_19 stage2PermTbl_1_0_20 stage2PermTbl_1_0_21 stage2PermTbl_1_0_22 stage2PermTbl_1_0_23
private def stage2PermTbl_1_1_3 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_1_0_24 stage2PermTbl_1_0_25 stage2PermTbl_1_0_26 stage2PermTbl_1_0_27 stage2PermTbl_1_0_28 stage2PermTbl_1_0_29 stage2PermTbl_1_0_30 stage2PermTbl_1_0_31
def stage2PermTbl_1 : Oct3 (Oct Nat × Oct Nat) := .mk stage2PermTbl_1_1_0 stage2PermTbl_1_1_1 stage2PermTbl_1_1_2 stage2PermTbl_1_1_3 stage2PermTbl_1_d2 stage2PermTbl_1_d2 stage2PermTbl_1_d2 stage2PermTbl_1_d2

private def stage2PermTbl_2_0_0 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_1 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 1 6 7 3 2 4 5), (.mk 0 1 5 4 6 7 2 3)) ((.mk 0 1 7 6 2 3 5 4), (.mk 0 1 4 5 7 6 3 2)) ((.mk 0 1 5 4 6 7 2 3), (.mk 0 1 6 7 3 2 4 5)) ((.mk 0 1 4 5 7 6 3 2), (.mk 0 1 7 6 2 3 5 4))
private def stage2PermTbl_2_0_2 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 4 3 6 5 7), (.mk 0 2 1 4 3 6 5 7)) ((.mk 0 2 4 1 6 3 7 5), (.mk 0 3 1 5 2 7 4 6)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 2 5 7 4 1 3 6), (.mk 0 5 1 6 4 2 7 3)) ((.mk 0 2 7 5 1 4 6 3), (.mk 0 4 1 7 5 3 6 2)) ((.mk 0 2 6 3 5 7 1 4), (.mk 0 6 1 3 7 4 2 5)) ((.mk 0 2 3 6 7 5 4 1), (.mk 0 7 1 2 6 5 3 4))
private def stage2PermTbl_2_0_3 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_4 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_5 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 5 2 4 7 3 1 6), (.mk 0 6 2 5 3 1 7 4)) ((.mk 0 2 5 7 4 1 3 6), (.mk 0 5 1 6 4 2 7 3)) ((.mk 0 2 7 5 1 4 6 3), (.mk 0 4 1 7 5 3 6 2)) ((.mk 0 5 4 2 3 7 6 1), (.mk 0 7 3 4 2 1 6 5)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 1 0 2 3 7 6 5 4), (.mk 1 0 2 3 7 6 5 4)) ((.mk 1 0 3 2 6 7 4 5), (.mk 1 0 3 2 6 7 4 5)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6))
private def stage2PermTbl_2_0_6 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 6 1 3 7 4 2 5), (.mk 0 2 6 3 5 7 1 4)) ((.mk 0 2 5 7 4 1 3 6), (.mk 0 5 1 6 4 2 7 3)) ((.mk 0 2 7 5 1 4 6 3), (.mk 0 4 1 7 5 3 6 2)) ((.mk 0 6 3 1 4 7 5 2), (.mk 0 3 7 2 4 6 1 5)) ((.mk 0 2 1 4 3 6 5 7), (.mk 0 2 1 4 3 6 5 7)) ((.mk 1 5 2 6 3 0 4 7), (.mk 5 0 2 4 6 1 3 7)) ((.mk 1 5 6 2 0 3 7 4), (.mk 4 0 3 5 7 1 2 6)) ((.mk 0 2 4 1 6 3 7 5), (.mk 0 3 1 5 2 7 4 6))
private def stage2PermTbl_2_0_7 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_8 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_9 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 4 3 6 5 7), (.mk 0 2 1 4 3 6 5 7)) ((.mk 0 6 4 7 2 5 1 3), (.mk 0 6 4 7 2 5 1 3)) ((.mk 1 5 3 0 7 4 6 2), (.mk 3 0 7 2 5 1 6 4)) ((.mk 0 2 3 6 7 5 4 1), (.mk 0 7 1 2 6 5 3 4)) ((.mk 0 2 4 1 6 3 7 5), (.mk 0 3 1 5 2 7 4 6)) ((.mk 0 6 7 4 5 2 3 1), (.mk 0 7 5 6 3 4 1 2)) ((.mk 1 5 0 3 4 7 2 6), (.mk 2 0 6 3 4 1 7 5)) ((.mk 0 2 6 3 5 7 1 4), (.mk 0 6 1 3 7 4 2 5))
private def stage2PermTbl_2_0_10 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 2 1 4 3 6 5 7), (.mk 0 2 1 4 3 6 5 7)) ((.mk 0 5 3 7 1 6 2 4), (.mk 0 4 6 2 7 1 5 3)) ((.mk 1 0 7 6 4 5 3 2), (.mk 1 0 7 6 4 5 3 2)) ((.mk 0 1 4 5 7 6 3 2), (.mk 0 1 7 6 2 3 5 4)) ((.mk 0 2 4 1 6 3 7 5), (.mk 0 3 1 5 2 7 4 6)) ((.mk 0 5 7 3 6 1 4 2), (.mk 0 5 7 3 6 1 4 2)) ((.mk 1 0 6 7 5 4 2 3), (.mk 1 0 6 7 5 4 2 3)) ((.mk 0 1 5 4 6 7 2 3), (.mk 0 1 6 7 3 2 4 5))
private def stage2PermTbl_2_0_11 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_12 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_13 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 6 2 5 3 1 7 4), (.mk 0 5 2 4 7 3 1 6)) ((.mk 0 2 3 6 7 5 4 1), (.mk 0 7 1 2 6 5 3 4)) ((.mk 1 5 4 7 6 2 3 0), (.mk 7 0 5 6 2 1 4 3)) ((.mk 0 2 5 7 4 1 3 6), (.mk 0 5 1 6 4 2 7 3)) ((.mk 1 5 7 4 2 6 0 3), (.mk 6 0 4 7 3 1 5 2)) ((.mk 0 2 7 5 1 4 6 3), (.mk 0 4 1 7 5 3 6 2)) ((.mk 0 6 5 2 1 3 4 7), (.mk 0 4 3 5 6 2 1 7)) ((.mk 0 2 6 3 5 7 1 4), (.mk 0 6 1 3 7 4 2 5))
private def stage2PermTbl_2_0_14 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 5 1 6 4 2 7 3), (.mk 0 2 5 7 4 1 3 6)) ((.mk 0 2 3 6 7 5 4 1), (.mk 0 7 1 2 6 5 3 4)) ((.mk 1 0 5 4 3 2 7 6), (.mk 1 0 5 4 3 2 7 6)) ((.mk 0 1 6 7 3 2 4 5), (.mk 0 1 5 4 6 7 2 3)) ((.mk 1 0 4 5 2 3 6 7), (.mk 1 0 4 5 2 3 6 7)) ((.mk 0 1 7 6 2 3 5 4), (.mk 0 1 4 5 7 6 3 2)) ((.mk 0 5 6 1 2 4 3 7), (.mk 0 3 4 6 5 1 2 7)) ((.mk 0 2 6 3 5 7 1 4), (.mk 0 6 1 3 7 4 2 5))
private def stage2PermTbl_2_0_15 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_16 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_17 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 4 2 6 1 7 3 5), (.mk 0 4 2 6 1 7 3 5)) ((.mk 0 4 3 5 6 2 1 7), (.mk 0 6 5 2 1 3 4 7)) ((.mk 0 3 5 1 7 2 6 4), (.mk 0 3 5 1 7 2 6 4)) ((.mk 0 3 6 4 1 5 7 2), (.mk 0 4 7 1 3 5 2 6)) ((.mk 0 3 7 2 4 6 1 5), (.mk 0 6 3 1 4 7 5 2)) ((.mk 0 5 7 3 6 1 4 2), (.mk 0 5 7 3 6 1 4 2)) ((.mk 0 3 2 7 6 4 5 1), (.mk 0 7 2 1 5 6 4 3)) ((.mk 0 6 4 7 2 5 1 3), (.mk 0 6 4 7 2 5 1 3))
private def stage2PermTbl_2_0_18 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 5 2 7 4 6), (.mk 0 2 4 1 6 3 7 5)) ((.mk 0 3 4 6 5 1 2 7), (.mk 0 5 6 1 2 4 3 7)) ((.mk 0 4 6 2 7 1 5 3), (.mk 0 5 3 7 1 6 2 4)) ((.mk 0 4 5 3 2 6 7 1), (.mk 0 7 4 3 1 2 5 6)) ((.mk 0 3 7 2 4 6 1 5), (.mk 0 6 3 1 4 7 5 2)) ((.mk 0 6 7 4 5 2 3 1), (.mk 0 7 5 6 3 4 1 2)) ((.mk 0 3 2 7 6 4 5 1), (.mk 0 7 2 1 5 6 4 3)) ((.mk 0 5 3 7 1 6 2 4), (.mk 0 4 6 2 7 1 5 3))
private def stage2PermTbl_2_0_19 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_20 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_21 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 7 2 1 5 6 4 3), (.mk 0 3 2 7 6 4 5 1)) ((.mk 0 7 6 5 4 3 2 1), (.mk 0 7 6 5 4 3 2 1)) ((.mk 0 7 5 6 3 4 1 2), (.mk 0 6 7 4 5 2 3 1)) ((.mk 0 7 4 3 1 2 5 6), (.mk 0 4 5 3 2 6 7 1)) ((.mk 1 2 5 3 6 4 0 7), (.mk 6 0 1 3 5 2 4 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 7 1 2 6 5 3 4), (.mk 0 2 3 6 7 5 4 1)) ((.mk 0 7 3 4 2 1 6 5), (.mk 0 5 4 2 3 7 6 1))
private def stage2PermTbl_2_0_22 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 7 1 2 6 5 3 4), (.mk 0 2 3 6 7 5 4 1)) ((.mk 0 7 5 6 3 4 1 2), (.mk 0 6 7 4 5 2 3 1)) ((.mk 0 7 6 5 4 3 2 1), (.mk 0 7 6 5 4 3 2 1)) ((.mk 0 7 3 4 2 1 6 5), (.mk 0 5 4 2 3 7 6 1)) ((.mk 1 2 0 7 3 5 6 4), (.mk 2 0 1 4 7 5 6 3)) ((.mk 0 1 3 2 5 4 7 6), (.mk 0 1 3 2 5 4 7 6)) ((.mk 0 7 2 1 5 6 4 3), (.mk 0 3 2 7 6 4 5 1)) ((.mk 0 7 4 3 1 2 5 6), (.mk 0 4 5 3 2 6 7 1))
private def stage2PermTbl_2_0_23 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_24 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_25 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 5 2 7 4 6), (.mk 0 2 4 1 6 3 7 5)) ((.mk 0 5 4 2 3 7 6 1), (.mk 0 7 3 4 2 1 6 5)) ((.mk 0 4 1 7 5 3 6 2), (.mk 0 2 7 5 1 4 6 3)) ((.mk 0 4 3 5 6 2 1 7), (.mk 0 6 5 2 1 3 4 7)) ((.mk 0 3 6 4 1 5 7 2), (.mk 0 4 7 1 3 5 2 6)) ((.mk 0 3 7 2 4 6 1 5), (.mk 0 6 3 1 4 7 5 2)) ((.mk 0 6 1 3 7 4 2 5), (.mk 0 2 6 3 5 7 1 4)) ((.mk 0 3 5 1 7 2 6 4), (.mk 0 3 5 1 7 2 6 4))
private def stage2PermTbl_2_0_26 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 1 5 2 7 4 6), (.mk 0 2 4 1 6 3 7 5)) ((.mk 0 6 3 1 4 7 5 2), (.mk 0 3 7 2 4 6 1 5)) ((.mk 0 3 2 7 6 4 5 1), (.mk 0 7 2 1 5 6 4 3)) ((.mk 0 3 4 6 5 1 2 7), (.mk 0 5 6 1 2 4 3 7)) ((.mk 0 4 5 3 2 6 7 1), (.mk 0 7 4 3 1 2 5 6)) ((.mk 0 4 7 1 3 5 2 6), (.mk 0 3 6 4 1 5 7 2)) ((.mk 0 5 2 4 7 3 1 6), (.mk 0 6 2 5 3 1 7 4)) ((.mk 0 3 5 1 7 2 6 4), (.mk 0 3 5 1 7 2 6 4))
private def stage2PermTbl_2_0_27 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_28 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_0_29 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 3 2 7 6 4 5 1), (.mk 0 7 2 1 5 6 4 3)) ((.mk 0 3 5 1 7 2 6 4), (.mk 0 3 5 1 7 2 6 4)) ((.mk 0 5 1 6 4 2 7 3), (.mk 0 2 5 7 4 1 3 6)) ((.mk 0 3 6 4 1 5 7 2), (.mk 0 4 7 1 3 5 2 6)) ((.mk 0 4 2 6 1 7 3 5), (.mk 0 4 2 6 1 7 3 5)) ((.mk 0 4 7 1 3 5 2 6), (.mk 0 3 6 4 1 5 7 2)) ((.mk 0 3 4 6 5 1 2 7), (.mk 0 5 6 1 2 4 3 7)) ((.mk 0 6 5 2 1 3 4 7), (.mk 0 4 3 5 6 2 1 7))
private def stage2PermTbl_2_0_30 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 4 1 7 5 3 6 2), (.mk 0 2 7 5 1 4 6 3)) ((.mk 0 4 6 2 7 1 5 3), (.mk 0 5 3 7 1 6 2 4)) ((.mk 0 6 2 5 3 1 7 4), (.mk 0 5 2 4 7 3 1 6)) ((.mk 0 3 6 4 1 5 7 2), (.mk 0 4 7 1 3 5 2 6)) ((.mk 0 3 1 5 2 7 4 6), (.mk 0 2 4 1 6 3 7 5)) ((.mk 0 3 7 2 4 6 1 5), (.mk 0 6 3 1 4 7 5 2)) ((.mk 0 3 4 6 5 1 2 7), (.mk 0 5 6 1 2 4 3 7)) ((.mk 0 5 6 1 2 4 3 7), (.mk 0 3 4 6 5 1 2 7))
private def stage2PermTbl_2_0_31 : Oct (Oct Nat × Oct Nat) := .mk ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)) ((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7))
private def stage2PermTbl_2_d1 : Oct (Oct Nat × Oct Nat) := emptyOct (((.mk 0 1 2 3 4 5 6 7), (.mk 0 1 2 3 4 5 6 7)))
private def stage2PermTbl_2_d2 : Oct2 (Oct Nat × Oct Nat) := emptyOct stage2PermTbl_2_d1
private def stage2PermTbl_2_1_0 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_2_0_0 stage2PermTbl_2_0_1 stage2PermTbl_2_0_2 stage2PermTbl_2_0_3 stage2PermTbl_2_0_4 stage2PermTbl_2_0_5 stage2PermTbl_2_0_6 stage2PermTbl_2_0_7
private def stage2PermTbl_2_1_1 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_2_0_8 stage2PermTbl_2_0_9 stage2PermTbl_2_0_10 stage2PermTbl_2_0_11 stage2PermTbl_2_0_12 stage2PermTbl_2_0_13 stage2PermTbl_2_0_14 stage2PermTbl_2_0_15
private def stage2PermTbl_2_1_2 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_2_0_16 stage2PermTbl_2_0_17 stage2PermTbl_2_0_18 stage2PermTbl_2_0_19 stage2PermTbl_2_0_20 stage2PermTbl_2_0_21 stage2PermTbl_2_0_22 stage2PermTbl_2_0_23
private def stage2PermTbl_2_1_3 : Oct2 (Oct Nat × Oct Nat) := .mk stage2PermTbl_2_0_24 stage2PermTbl_2_0_25 stage2PermTbl_2_0_26 stage2PermTbl_2_0_27 stage2PermTbl_2_0_28 stage2PermTbl_2_0_29 stage2PermTbl_2_0_30 stage2PermTbl_2_0_31
def stage2PermTbl_2 : Oct3 (Oct Nat × Oct Nat) := .mk stage2PermTbl_2_1_0 stage2PermTbl_2_1_1 stage2PermTbl_2_1_2 stage2PermTbl_2_1_3 stage2PermTbl_2_d2 stage2PermTbl_2_d2 stage2PermTbl_2_d2 stage2PermTbl_2_d2

def stage2Orb (c r : Nat) : Nat :=
  match c with
  | 0 => get3 stage2OrbTbl_0 r
  | 1 => get3 stage2OrbTbl_1 r
  | _ => get3 stage2OrbTbl_2 r

def stage2Perm (c r : Nat) : Oct Nat × Oct Nat :=
  match c with
  | 0 => get3 stage2PermTbl_0 r
  | 1 => get3 stage2PermTbl_1 r
  | _ => get3 stage2PermTbl_2 r

/-! ### 4. Structured original-clause generator for pure-448 RUP certificates -/

inductive OrigTag where
  | noPM (mi : Nat)
  | blk (b k : Nat)
  | triX (mi c0 c1 c2 : Nat)
  | pairX (mi sp side half : Nat)
  | triY (mi c0 c1 c2 : Nat)
  | pairY (mi sp side half : Nat)

def posU (e : Nat) : Nat := 2 * e
def negU (e : Nat) : Nat := 2 * e + 1
def posPX (b t : Nat) : Nat := 2 * (28 + 3 * b + t)
def negPX (b t : Nat) : Nat := 2 * (28 + 3 * b + t) + 1
def posPY (b t : Nat) : Nat := 2 * (238 + 3 * b + t)
def negPY (b t : Nat) : Nat := 2 * (238 + 3 * b + t) + 1

def splitSideLit (isX : Bool) (mi sp side : Nat) : Nat :=
  let (s0, s1, s2) := matchSplits mi
  let (b1, t1, b2, t2) := match sp with | 0 => s0 | 1 => s1 | _ => s2
  let (b, t) := if side == 0 then (b1, t1) else (b2, t2)
  if isX then posPX b t else posPY b t

def splitEdgePair (mi sp half : Nat) : Nat × Nat :=
  let (e0, e1, e2, e3) := matchEdges mi
  match sp, half with
  | 0, 0 => (e0, e1)
  | 0, _ => (e2, e3)
  | 1, 0 => (e0, e2)
  | 1, _ => (e1, e3)
  | _, 0 => (e0, e3)
  | _, _ => (e1, e2)

def origClause (rx ry : Nat) : OrigTag → Option (List Nat)
  | .noPM mi =>
    if mi < 105 then
      let (e0, e1, e2, e3) := matchEdges mi
      some [posU e0, posU e1, posU e2, posU e3]
    else none
  | .blk b k =>
    if b < 70 then
      match k with
      | 0 => some [negPX b 0, negPX b 1, negPY b 2]
      | 1 => some [negPX b 0, negPY b 1, negPX b 2]
      | 2 => some [negPY b 0, negPX b 1, negPX b 2]
      | 3 => some [negPY b 0, negPY b 1, negPX b 2]
      | 4 => some [negPY b 0, negPX b 1, negPY b 2]
      | 5 => some [negPX b 0, negPY b 1, negPY b 2]
      | _ => none
    else none
  | .triX mi c0 c1 c2 =>
    if mi < 105 && rowBit rx mi then
      some [splitSideLit true mi 0 c0, splitSideLit true mi 1 c1, splitSideLit true mi 2 c2]
    else none
  | .pairX mi sp side half =>
    if mi < 105 && rowBit rx mi then
      let (ea, eb) := splitEdgePair mi sp half
      some [splitSideLit true mi sp side, posU ea, posU eb]
    else none
  | .triY mi c0 c1 c2 =>
    if mi < 105 && rowBit ry mi then
      some [splitSideLit false mi 0 c0, splitSideLit false mi 1 c1, splitSideLit false mi 2 c2]
    else none
  | .pairY mi sp side half =>
    if mi < 105 && rowBit ry mi then
      let (ea, eb) := splitEdgePair mi sp half
      some [splitSideLit false mi sp side, negU ea, negU eb]
    else none

def checkOrigRange (rx ry : Nat) (db : Oct4 (List Nat)) : Nat → List OrigTag → Bool
  | _, [] => true
  | idx, tag :: rest =>
    (origClause rx ry tag == some (get4 db idx)) && checkOrigRange rx ry db (idx + 1) rest

/-! ### 5. Pure-kernel verification of all finite table identities (`rfl`) -/

def allNat (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => f m && allNat m f

theorem allNat_sound : ∀ (n : Nat) (f : Nat → Bool),
    allNat n f = true → ∀ i, i < n → f i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, f, h, i, hi => by
    unfold allNat at h
    have h1 : f m = true := by cases hf : f m <;> simp [hf] at h ⊢
    have h2 : allNat m f = true := by rw [h1] at h; simpa using h
    by_cases heq : i = m
    · subst heq; exact h1
    · exact allNat_sound m f h2 i (by omega)

def checkMatchRow (i : Nat) : Bool :=
  let m := get3 matchMateTbl i
  let invOk := allNat 8 fun x => m.get x < 8 && m.get x != x && m.get (m.get x) == x
  let encOk := encodeMate (fun x => m.get x) == i
  let (e0, e1, e2, e3) := matchEdges i
  let edgeOk (e : Nat) : Bool :=
    e < 28 && let (a, b) := pair28 e; a < b && b < 8 && m.get a == b
  let edgesOk := edgeOk e0 && edgeOk e1 && edgeOk e2 && edgeOk e3 &&
    e0 != e1 && e0 != e2 && e0 != e3 && e1 != e2 && e1 != e3 && e2 != e3
  let blkMatchPair (b t : Nat) : (Nat × Nat) × (Nat × Nat) :=
    let (a, c, d, e) := block70 b
    match t with
    | 0 => ((a, c), (d, e))
    | 1 => ((a, d), (c, e))
    | _ => ((a, e), (c, d))
  let splitOk (sp : Nat) : Bool :=
    let (s0, s1, s2) := matchSplits i
    let (b1, t1, b2, t2) := match sp with | 0 => s0 | 1 => s1 | _ => s2
    let (ea, eb) := splitEdgePair i sp 0
    let (ec, ed) := splitEdgePair i sp 1
    let (p1a, p1b) := blkMatchPair b1 t1
    let (p2a, p2b) := blkMatchPair b2 t2
    b1 < 70 && t1 < 3 && b2 < 70 && t2 < 3 &&
    ((p1a == pair28 ea && p1b == pair28 eb) || (p1a == pair28 eb && p1b == pair28 ea)) &&
    ((p2a == pair28 ec && p2b == pair28 ed) || (p2a == pair28 ed && p2b == pair28 ec))
  invOk && encOk && edgesOk && splitOk 0 && splitOk 1 && splitOk 2

theorem match105_tables_ok : allNat 105 checkMatchRow = true := rfl

theorem pair28_strict_ok :
    allNat 28 (fun e => let (a, b) := pair28 e; a < b && b < 8) = true := rfl

theorem block70_strict_ok :
    allNat 70 (fun b => let (a, c, d, e) := block70 b; a < c && c < d && d < e && e < 8) = true := rfl

theorem pivRow_eq_hConn_ok :
    allNat 8 (fun k => allNat 105 (fun j => pivRow k j == hConn (piv8 k) j)) = true := rfl

theorem pivRow_recon_ok :
    allNat 8 (fun k => allNat 105 (fun j => pivRow k j == reconFromPivs (pivRow k) j)) = true := rfl

theorem pivToR_ok_0 : allNat 64 (fun pm => pivToR pm < 256 && allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k))) = true := rfl
theorem pivToR_ok_1 : allNat 64 (fun d => let pm := 64 + d; pivToR pm < 256 && allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k))) = true := rfl
theorem pivToR_ok_2 : allNat 64 (fun d => let pm := 128 + d; pivToR pm < 256 && allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k))) = true := rfl
theorem pivToR_ok_3 : allNat 64 (fun d => let pm := 192 + d; pivToR pm < 256 && allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k))) = true := rfl

theorem pivToR_ok (pm : Nat) (hpm : pm < 256) :
    pivToR pm < 256 ∧ ∀ k, k < 8 → bit8 pm k = rowBit (pivToR pm) (piv8 k) := by
  have h : (pivToR pm < 256 && allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k))) = true := by
    by_cases h0 : pm < 64
    · exact allNat_sound 64 _ pivToR_ok_0 pm h0
    · by_cases h1 : pm < 128
      · have := allNat_sound 64 _ pivToR_ok_1 (pm - 64) (by omega)
        simpa [show 64 + (pm - 64) = pm by omega] using this
      · by_cases h2 : pm < 192
        · have := allNat_sound 64 _ pivToR_ok_2 (pm - 128) (by omega)
          simpa [show 128 + (pm - 128) = pm by omega] using this
        · have := allNat_sound 64 _ pivToR_ok_3 (pm - 192) (by omega)
          simpa [show 192 + (pm - 192) = pm by omega] using this
  have h1 : decide (pivToR pm < 256) = true := by
    cases hd : decide (pivToR pm < 256) <;> simp [hd] at h ⊢
  have h2 : allNat 8 (fun k => bit8 pm k == rowBit (pivToR pm) (piv8 k)) = true := by
    rw [h1] at h; simpa using h
  refine ⟨of_decide_eq_true h1, fun k hk => ?_⟩
  have hbk := allNat_sound 8 _ h2 k hk
  simpa using hbk

def rowBitBools (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Nat) : Bool :=
  xor (if b0 then pivRow 0 j else false)
    (xor (if b1 then pivRow 1 j else false)
      (xor (if b2 then pivRow 2 j else false)
        (xor (if b3 then pivRow 3 j else false)
          (xor (if b4 then pivRow 4 j else false)
            (xor (if b5 then pivRow 5 j else false)
              (xor (if b6 then pivRow 6 j else false)
                (if b7 then pivRow 7 j else false)))))))

def checkHRowAux (m1 : Oct Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  match m1 with
  | m1@(.mk _ _ _ _ _ _ _ _) =>
    allNat 105 fun j =>
      hConnMates m1 (get3 matchMateTbl j) == rowBitBools b0 b1 b2 b3 b4 b5 b6 b7 j

def checkHRow (i : Nat) : Bool :=
  let c := coeff105 i
  checkHRowAux (get3 matchMateTbl i)
    (bit8 c 0) (bit8 c 1) (bit8 c 2) (bit8 c 3) (bit8 c 4) (bit8 c 5) (bit8 c 6) (bit8 c 7)

theorem hConn_eq_rowBit_0 : allNat 21 (fun d => checkHRow d) = true := rfl
theorem hConn_eq_rowBit_1 : allNat 21 (fun d => checkHRow (21 + d)) = true := rfl
theorem hConn_eq_rowBit_2 : allNat 21 (fun d => checkHRow (42 + d)) = true := rfl
theorem hConn_eq_rowBit_3 : allNat 21 (fun d => checkHRow (63 + d)) = true := rfl
theorem hConn_eq_rowBit_4 : allNat 21 (fun d => checkHRow (84 + d)) = true := rfl

private theorem rowBitBools_eq_rowBit (c j : Nat) :
    rowBitBools (bit8 c 0) (bit8 c 1) (bit8 c 2) (bit8 c 3)
      (bit8 c 4) (bit8 c 5) (bit8 c 6) (bit8 c 7) j = rowBit c j := by
  unfold rowBitBools rowBit
  cases bit8 c 0 <;> cases bit8 c 1 <;> cases bit8 c 2 <;> cases bit8 c 3 <;>
    cases bit8 c 4 <;> cases bit8 c 5 <;> cases bit8 c 6 <;> cases bit8 c 7 <;> rfl

theorem hConn_eq_rowBit (i j : Nat) (hi : i < 105) (hj : j < 105) :
    hConn i j = rowBit (coeff105 i) j := by
  have hrow : checkHRow i = true := by
    by_cases h0 : i < 21
    · exact allNat_sound 21 _ hConn_eq_rowBit_0 i h0
    · by_cases h1 : i < 42
      · have := allNat_sound 21 _ hConn_eq_rowBit_1 (i - 21) (by omega)
        simpa [show 21 + (i - 21) = i by omega] using this
      · by_cases h2 : i < 63
        · have := allNat_sound 21 _ hConn_eq_rowBit_2 (i - 42) (by omega)
          simpa [show 42 + (i - 42) = i by omega] using this
        · by_cases h3 : i < 84
          · have := allNat_sound 21 _ hConn_eq_rowBit_3 (i - 63) (by omega)
            simpa [show 63 + (i - 63) = i by omega] using this
          · have := allNat_sound 21 _ hConn_eq_rowBit_4 (i - 84) (by omega)
            simpa [show 84 + (i - 84) = i by omega] using this
  have h : hConnMates (get3 matchMateTbl i) (get3 matchMateTbl j) =
      rowBitBools (bit8 (coeff105 i) 0) (bit8 (coeff105 i) 1) (bit8 (coeff105 i) 2)
        (bit8 (coeff105 i) 3) (bit8 (coeff105 i) 4) (bit8 (coeff105 i) 5)
        (bit8 (coeff105 i) 6) (bit8 (coeff105 i) 7) j := by
    unfold checkHRow checkHRowAux at hrow
    cases hm : get3 matchMateTbl i with
    | mk _ _ _ _ _ _ _ _ =>
      rw [hm] at hrow
      have h1 := allNat_sound 105 _ hrow j hj
      simpa [hm] using h1
  simpa [hConn, rowBitBools_eq_rowBit] using h

def checkStage1Entry (r : Nat) : Bool :=
  if r == 0 then true
  else
    let c := stage1Rep r
    let (p, q) := stage1Perm r
    c < 3 && isBijective8Pair p q &&
    allNat 8 fun k => rowBit r (permMatchAux q p (piv8 k)) == rowBit (canonX c) (piv8 k)

theorem stage1_ok_0 : allNat 64 (fun d => checkStage1Entry d) = true := rfl
theorem stage1_ok_1 : allNat 64 (fun d => checkStage1Entry (64 + d)) = true := rfl
theorem stage1_ok_2 : allNat 64 (fun d => checkStage1Entry (128 + d)) = true := rfl
theorem stage1_ok_3 : allNat 64 (fun d => checkStage1Entry (192 + d)) = true := rfl

theorem stage1_ok (r : Nat) (hr : r < 256) : checkStage1Entry r = true := by
  by_cases h0 : r < 64
  · exact allNat_sound 64 _ stage1_ok_0 r h0
  · by_cases h1 : r < 128
    · have := allNat_sound 64 _ stage1_ok_1 (r - 64) (by omega)
      simpa [show 64 + (r - 64) = r by omega] using this
    · by_cases h2 : r < 192
      · have := allNat_sound 64 _ stage1_ok_2 (r - 128) (by omega)
        simpa [show 128 + (r - 128) = r by omega] using this
      · have := allNat_sound 64 _ stage1_ok_3 (r - 192) (by omega)
        simpa [show 192 + (r - 192) = r by omega] using this

def checkStage2Entry (c ry : Nat) : Bool :=
  if !pair8 (canonX c) ry then true
  else
    let o := stage2Orb c ry
    let (p, q) := stage2Perm c ry
    let (ox, oy) := orbRep o
    o < 13 && ox == canonX c && isBijective8Pair p q &&
    allNat 8 (fun k => rowBit (canonX c) (permMatchAux q p (piv8 k)) == rowBit ox (piv8 k)) &&
    allNat 8 (fun k => rowBit ry (permMatchAux q p (piv8 k)) == rowBit oy (piv8 k))

theorem stage2_ok_0_0 : allNat 64 (fun d => checkStage2Entry 0 d) = true := rfl
theorem stage2_ok_0_1 : allNat 64 (fun d => checkStage2Entry 0 (64 + d)) = true := rfl
theorem stage2_ok_0_2 : allNat 64 (fun d => checkStage2Entry 0 (128 + d)) = true := rfl
theorem stage2_ok_0_3 : allNat 64 (fun d => checkStage2Entry 0 (192 + d)) = true := rfl

theorem stage2_ok_1_0 : allNat 64 (fun d => checkStage2Entry 1 d) = true := rfl
theorem stage2_ok_1_1 : allNat 64 (fun d => checkStage2Entry 1 (64 + d)) = true := rfl
theorem stage2_ok_1_2 : allNat 64 (fun d => checkStage2Entry 1 (128 + d)) = true := rfl
theorem stage2_ok_1_3 : allNat 64 (fun d => checkStage2Entry 1 (192 + d)) = true := rfl

theorem stage2_ok_2_0 : allNat 64 (fun d => checkStage2Entry 2 d) = true := rfl
theorem stage2_ok_2_1 : allNat 64 (fun d => checkStage2Entry 2 (64 + d)) = true := rfl
theorem stage2_ok_2_2 : allNat 64 (fun d => checkStage2Entry 2 (128 + d)) = true := rfl
theorem stage2_ok_2_3 : allNat 64 (fun d => checkStage2Entry 2 (192 + d)) = true := rfl

theorem stage2_ok (c ry : Nat) (hc : c < 3) (hry : ry < 256) :
    checkStage2Entry c ry = true := by
  have go : ∀ (h0 : allNat 64 (fun d => checkStage2Entry c d) = true)
      (h1 : allNat 64 (fun d => checkStage2Entry c (64 + d)) = true)
      (h2 : allNat 64 (fun d => checkStage2Entry c (128 + d)) = true)
      (h3 : allNat 64 (fun d => checkStage2Entry c (192 + d)) = true),
      checkStage2Entry c ry = true := by
    intro h0 h1 h2 h3
    by_cases a0 : ry < 64
    · exact allNat_sound 64 _ h0 ry a0
    · by_cases a1 : ry < 128
      · have := allNat_sound 64 _ h1 (ry - 64) (by omega)
        simpa [show 64 + (ry - 64) = ry by omega] using this
      · by_cases a2 : ry < 192
        · have := allNat_sound 64 _ h2 (ry - 128) (by omega)
          simpa [show 128 + (ry - 128) = ry by omega] using this
        · have := allNat_sound 64 _ h3 (ry - 192) (by omega)
          simpa [show 192 + (ry - 192) = ry by omega] using this
  match c with
  | 0 => exact go stage2_ok_0_0 stage2_ok_0_1 stage2_ok_0_2 stage2_ok_0_3
  | 1 => exact go stage2_ok_1_0 stage2_ok_1_1 stage2_ok_1_2 stage2_ok_1_3
  | 2 => exact go stage2_ok_2_0 stage2_ok_2_1 stage2_ok_2_2 stage2_ok_2_3
  | _ + 3 => omega

end EightCutCert
end Sheehan
