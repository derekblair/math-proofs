import MathProofs.C6Sharp.Charts
import MathProofs.C6Sharp.Stocks

/-! Check the path obstructions and paired bounds for the regular chart and degree cases. -/

open Finset

namespace C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def pairedUpper (k : ℕ) (g : Graph) (Δ : ℕ) (paths : List (ContactPath k)) : ℕ :=
  let D := pairedMaskBank g Δ paths
  (insideCand (k := k) g).card +
    ∑ q : Fin k, max (pairRoom g Δ D (pairEnd q false))
      (max (pairRoom g Δ D (pairEnd q true)) (pairCross g D q))

def caseGraph3 (i : Nat) : C6Skeleton.Graph := supportBank3[i]!
def paths3_0 : List (ContactPath 3) := [⟨0,2,6440208⟩, ⟨0,4,6562576⟩, ⟨1,3,6497361⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_0 : paths3_0.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 0) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_0_5 : pairedUpper 3 (caseGraph3 0) 5 paths3_0 ≤ 15 := by decide +kernel
theorem regular_3_0_6 : pairedUpper 3 (caseGraph3 0) 6 paths3_0 ≤ 20 := by decide +kernel
theorem regular_3_0_7 : pairedUpper 3 (caseGraph3 0) 7 paths3_0 ≤ 25 := by decide +kernel
def paths3_1 : List (ContactPath 3) := [⟨0,1,6369856⟩, ⟨0,2,6440208⟩, ⟨0,3,6493504⟩, ⟨0,4,6562576⟩, ⟨1,3,6497281⟩, ⟨1,5,6636081⟩, ⟨2,3,6492226⟩, ⟨2,4,6553906⟩, ⟨2,5,6623298⟩, ⟨3,5,6635539⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_1 : paths3_1.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 1) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_1_5 : pairedUpper 3 (caseGraph3 1) 5 paths3_1 ≤ 15 := by decide +kernel
theorem regular_3_1_6 : pairedUpper 3 (caseGraph3 1) 6 paths3_1 ≤ 20 := by decide +kernel
theorem regular_3_1_7 : pairedUpper 3 (caseGraph3 1) 7 paths3_1 ≤ 25 := by decide +kernel
def paths3_2 : List (ContactPath 3) := [⟨0,1,6378544⟩, ⟨0,3,6505744⟩, ⟨0,4,6566416⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,5,6636289⟩, ⟨2,3,6505746⟩, ⟨2,4,6565906⟩, ⟨2,5,6636306⟩, ⟨3,4,6574339⟩, ⟨4,5,6623284⟩]
theorem pathsSound3_2 : paths3_2.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 2) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_2_5 : pairedUpper 3 (caseGraph3 2) 5 paths3_2 ≤ 15 := by decide +kernel
theorem regular_3_2_6 : pairedUpper 3 (caseGraph3 2) 6 paths3_2 ≤ 20 := by decide +kernel
theorem regular_3_2_7 : pairedUpper 3 (caseGraph3 2) 7 paths3_2 ≤ 25 := by decide +kernel
def paths3_3 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6443792⟩, ⟨0,3,6497552⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6436097⟩, ⟨1,3,6497537⟩, ⟨1,4,6567169⟩, ⟨2,3,6492242⟩, ⟨2,4,6574386⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨4,5,6619444⟩]
theorem pathsSound3_3 : paths3_3.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 3) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_3_5 : pairedUpper 3 (caseGraph3 3) 5 paths3_3 ≤ 15 := by decide +kernel
theorem regular_3_3_6 : pairedUpper 3 (caseGraph3 3) 6 paths3_3 ≤ 20 := by decide +kernel
theorem regular_3_3_7 : pairedUpper 3 (caseGraph3 3) 7 paths3_3 ≤ 25 := by decide +kernel
def paths3_4 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6443792⟩, ⟨0,3,6509072⟩, ⟨0,4,6574608⟩, ⟨0,5,6631952⟩, ⟨1,2,6436097⟩, ⟨1,3,6497537⟩, ⟨1,4,6574881⟩, ⟨2,3,6508562⟩, ⟨2,4,6574098⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨3,5,6619427⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_4 : paths3_4.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 4) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_4_5 : pairedUpper 3 (caseGraph3 4) 5 paths3_4 ≤ 15 := by decide +kernel
theorem regular_3_4_6 : pairedUpper 3 (caseGraph3 4) 6 paths3_4 ≤ 20 := by decide +kernel
theorem regular_3_4_7 : pairedUpper 3 (caseGraph3 4) 7 paths3_4 ≤ 25 := by decide +kernel
def paths3_5 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6435152⟩, ⟨0,3,6497552⟩, ⟨0,4,6566224⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6497537⟩, ⟨1,4,6574641⟩, ⟨2,3,6492242⟩, ⟨2,4,6574386⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨4,5,6619444⟩]
theorem pathsSound3_5 : paths3_5.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 5) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_5_5 : pairedUpper 3 (caseGraph3 5) 5 paths3_5 ≤ 15 := by decide +kernel
theorem regular_3_5_6 : pairedUpper 3 (caseGraph3 5) 6 paths3_5 ≤ 20 := by decide +kernel
theorem regular_3_5_7 : pairedUpper 3 (caseGraph3 5) 7 paths3_5 ≤ 25 := by decide +kernel
def paths3_6 : List (ContactPath 3) := [⟨0,1,6369856⟩, ⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6636048⟩, ⟨1,2,6435841⟩, ⟨1,3,6497281⟩, ⟨1,5,6636321⟩, ⟨2,3,6504466⟩, ⟨2,4,6553906⟩, ⟨2,5,6635538⟩, ⟨3,4,6553891⟩, ⟨3,5,6635539⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_6 : paths3_6.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 6) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_6_5 : pairedUpper 3 (caseGraph3 6) 5 paths3_6 ≤ 15 := by decide +kernel
theorem regular_3_6_6 : pairedUpper 3 (caseGraph3 6) 6 paths3_6 ≤ 20 := by decide +kernel
theorem regular_3_6_7 : pairedUpper 3 (caseGraph3 6) 7 paths3_6 ≤ 25 := by decide +kernel
def paths3_7 : List (ContactPath 3) := [⟨0,3,6505744⟩, ⟨0,4,6566416⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,5,6636321⟩, ⟨2,3,6505746⟩, ⟨2,4,6574386⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨4,5,6623796⟩]
theorem pathsSound3_7 : paths3_7.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 7) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_7_5 : pairedUpper 3 (caseGraph3 7) 5 paths3_7 ≤ 15 := by decide +kernel
theorem regular_3_7_6 : pairedUpper 3 (caseGraph3 7) 6 paths3_7 ≤ 20 := by decide +kernel
theorem regular_3_7_7 : pairedUpper 3 (caseGraph3 7) 7 paths3_7 ≤ 25 := by decide +kernel
def paths3_8 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6631952⟩, ⟨1,2,6436161⟩, ⟨1,4,6574881⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6635826⟩, ⟨3,4,6574371⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_8 : paths3_8.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 8) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_8_5 : pairedUpper 3 (caseGraph3 8) 5 paths3_8 ≤ 15 := by decide +kernel
theorem regular_3_8_6 : pairedUpper 3 (caseGraph3 8) 6 paths3_8 ≤ 20 := by decide +kernel
theorem regular_3_8_7 : pairedUpper 3 (caseGraph3 8) 7 paths3_8 ≤ 25 := by decide +kernel
def paths3_9 : List (ContactPath 3) := [⟨0,2,6435856⟩, ⟨0,3,6509584⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6436161⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_9 : paths3_9.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 9) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_9_5 : pairedUpper 3 (caseGraph3 9) 5 paths3_9 ≤ 15 := by decide +kernel
theorem regular_3_9_6 : pairedUpper 3 (caseGraph3 9) 6 paths3_9 ≤ 20 := by decide +kernel
theorem regular_3_9_7 : pairedUpper 3 (caseGraph3 9) 7 paths3_9 ≤ 25 := by decide +kernel
def paths3_10 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509072⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6444081⟩, ⟨1,3,6505761⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574611⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_10 : paths3_10.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 10) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_10_5 : pairedUpper 3 (caseGraph3 10) 5 paths3_10 ≤ 15 := by decide +kernel
theorem regular_3_10_6 : pairedUpper 3 (caseGraph3 10) 6 paths3_10 ≤ 20 := by decide +kernel
theorem regular_3_10_7 : pairedUpper 3 (caseGraph3 10) 7 paths3_10 ≤ 25 := by decide +kernel
def paths3_11 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6444081⟩, ⟨1,3,6509601⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574611⟩, ⟨3,5,6636051⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_11 : paths3_11.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 11) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_11_5 : pairedUpper 3 (caseGraph3 11) 5 paths3_11 ≤ 15 := by decide +kernel
theorem regular_3_11_6 : pairedUpper 3 (caseGraph3 11) 6 paths3_11 ≤ 20 := by decide +kernel
theorem regular_3_11_7 : pairedUpper 3 (caseGraph3 11) 7 paths3_11 ≤ 25 := by decide +kernel
def paths3_12 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6631952⟩, ⟨1,2,6440241⟩, ⟨1,3,6509601⟩, ⟨1,4,6574881⟩, ⟨1,5,6636081⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6635826⟩, ⟨3,4,6574371⟩, ⟨3,5,6636051⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_12 : paths3_12.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 12) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_12_5 : pairedUpper 3 (caseGraph3 12) 5 paths3_12 ≤ 15 := by decide +kernel
theorem regular_3_12_6 : pairedUpper 3 (caseGraph3 12) 6 paths3_12 ≤ 20 := by decide +kernel
theorem regular_3_12_7 : pairedUpper 3 (caseGraph3 12) 7 paths3_12 ≤ 25 := by decide +kernel
def paths3_13 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6436161⟩, ⟨1,3,6497601⟩, ⟨1,4,6574641⟩, ⟨2,3,6493266⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6559011⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_13 : paths3_13.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 13) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_13_5 : pairedUpper 3 (caseGraph3 13) 5 paths3_13 ≤ 15 := by decide +kernel
theorem regular_3_13_6 : pairedUpper 3 (caseGraph3 13) 6 paths3_13 ≤ 20 := by decide +kernel
theorem regular_3_13_7 : pairedUpper 3 (caseGraph3 13) 7 paths3_13 ≤ 25 := by decide +kernel
def paths3_14 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6440241⟩, ⟨1,3,6509121⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6563091⟩, ⟨3,5,6628371⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_14 : paths3_14.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 14) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_14_5 : pairedUpper 3 (caseGraph3 14) 5 paths3_14 ≤ 15 := by decide +kernel
theorem regular_3_14_6 : pairedUpper 3 (caseGraph3 14) 6 paths3_14 ≤ 20 := by decide +kernel
theorem regular_3_14_7 : pairedUpper 3 (caseGraph3 14) 7 paths3_14 ≤ 25 := by decide +kernel
def paths3_15 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6509121⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6563091⟩, ⟨3,5,6628371⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_15 : paths3_15.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 15) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_15_5 : pairedUpper 3 (caseGraph3 15) 5 paths3_15 ≤ 15 := by decide +kernel
theorem regular_3_15_6 : pairedUpper 3 (caseGraph3 15) 6 paths3_15 ≤ 20 := by decide +kernel
theorem regular_3_15_7 : pairedUpper 3 (caseGraph3 15) 7 paths3_15 ≤ 25 := by decide +kernel
def paths3_16 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6497601⟩, ⟨1,4,6574641⟩, ⟨1,5,6628161⟩, ⟨2,3,6504786⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6559011⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_16 : paths3_16.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 16) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_16_5 : pairedUpper 3 (caseGraph3 16) 5 paths3_16 ≤ 15 := by decide +kernel
theorem regular_3_16_6 : pairedUpper 3 (caseGraph3 16) 6 paths3_16 ≤ 20 := by decide +kernel
theorem regular_3_16_7 : pairedUpper 3 (caseGraph3 16) 7 paths3_16 ≤ 25 := by decide +kernel
def paths3_17 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6636048⟩, ⟨1,2,6435921⟩, ⟨1,3,6497361⟩, ⟨1,5,6636321⟩, ⟨2,3,6505746⟩, ⟨2,4,6574386⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨3,5,6636051⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_17 : paths3_17.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 17) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_17_5 : pairedUpper 3 (caseGraph3 17) 5 paths3_17 ≤ 15 := by decide +kernel
theorem regular_3_17_6 : pairedUpper 3 (caseGraph3 17) 6 paths3_17 ≤ 20 := by decide +kernel
theorem regular_3_17_7 : pairedUpper 3 (caseGraph3 17) 7 paths3_17 ≤ 25 := by decide +kernel
def paths3_18 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,5,6624291⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_18 : paths3_18.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 18) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_18_5 : pairedUpper 3 (caseGraph3 18) 5 paths3_18 ≤ 15 := by decide +kernel
theorem regular_3_18_6 : pairedUpper 3 (caseGraph3 18) 6 paths3_18 ≤ 20 := by decide +kernel
theorem regular_3_18_7 : pairedUpper 3 (caseGraph3 18) 7 paths3_18 ≤ 25 := by decide +kernel
def paths3_19 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6505744⟩, ⟨0,4,6562576⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,3,6497361⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_19 : paths3_19.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 19) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_19_5 : pairedUpper 3 (caseGraph3 19) 5 paths3_19 ≤ 15 := by decide +kernel
theorem regular_3_19_6 : pairedUpper 3 (caseGraph3 19) 6 paths3_19 ≤ 20 := by decide +kernel
theorem regular_3_19_7 : pairedUpper 3 (caseGraph3 19) 7 paths3_19 ≤ 25 := by decide +kernel
def paths3_20 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497552⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6505041⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨3,4,6563091⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_20 : paths3_20.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 20) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_20_5 : pairedUpper 3 (caseGraph3 20) 5 paths3_20 ≤ 15 := by decide +kernel
theorem regular_3_20_6 : pairedUpper 3 (caseGraph3 20) 6 paths3_20 ≤ 20 := by decide +kernel
theorem regular_3_20_7 : pairedUpper 3 (caseGraph3 20) 7 paths3_20 ≤ 25 := by decide +kernel
def paths3_21 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497552⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6505041⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨3,4,6563091⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_21 : paths3_21.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 21) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_21_5 : pairedUpper 3 (caseGraph3 21) 5 paths3_21 ≤ 15 := by decide +kernel
theorem regular_3_21_6 : pairedUpper 3 (caseGraph3 21) 6 paths3_21 ≤ 20 := by decide +kernel
theorem regular_3_21_7 : pairedUpper 3 (caseGraph3 21) 7 paths3_21 ≤ 25 := by decide +kernel
def paths3_22 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6505744⟩, ⟨0,4,6562576⟩, ⟨0,5,6636304⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_22 : paths3_22.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 22) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_22_5 : pairedUpper 3 (caseGraph3 22) 5 paths3_22 ≤ 15 := by decide +kernel
theorem regular_3_22_6 : pairedUpper 3 (caseGraph3 22) 6 paths3_22 ≤ 20 := by decide +kernel
theorem regular_3_22_7 : pairedUpper 3 (caseGraph3 22) 7 paths3_22 ≤ 25 := by decide +kernel
def paths3_23 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,4,6562576⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_23 : paths3_23.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 23) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_23_5 : pairedUpper 3 (caseGraph3 23) 5 paths3_23 ≤ 15 := by decide +kernel
theorem regular_3_23_6 : pairedUpper 3 (caseGraph3 23) 6 paths3_23 ≤ 20 := by decide +kernel
theorem regular_3_23_7 : pairedUpper 3 (caseGraph3 23) 7 paths3_23 ≤ 25 := by decide +kernel
def paths3_24 : List (ContactPath 3) := [⟨0,3,6505744⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_24 : paths3_24.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 24) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_24_5 : pairedUpper 3 (caseGraph3 24) 5 paths3_24 ≤ 15 := by decide +kernel
theorem regular_3_24_6 : pairedUpper 3 (caseGraph3 24) 6 paths3_24 ≤ 20 := by decide +kernel
theorem regular_3_24_7 : pairedUpper 3 (caseGraph3 24) 7 paths3_24 ≤ 25 := by decide +kernel
def paths3_25 : List (ContactPath 3) := [⟨0,3,6497552⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,4,6574641⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_25 : paths3_25.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 25) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_25_5 : pairedUpper 3 (caseGraph3 25) 5 paths3_25 ≤ 15 := by decide +kernel
theorem regular_3_25_6 : pairedUpper 3 (caseGraph3 25) 6 paths3_25 ≤ 20 := by decide +kernel
theorem regular_3_25_7 : pairedUpper 3 (caseGraph3 25) 7 paths3_25 ≤ 25 := by decide +kernel
def paths3_26 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6497552⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,4,6574641⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_26 : paths3_26.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 26) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_26_5 : pairedUpper 3 (caseGraph3 26) 5 paths3_26 ≤ 15 := by decide +kernel
theorem regular_3_26_6 : pairedUpper 3 (caseGraph3 26) 6 paths3_26 ≤ 20 := by decide +kernel
theorem regular_3_26_7 : pairedUpper 3 (caseGraph3 26) 7 paths3_26 ≤ 25 := by decide +kernel
def paths3_27 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6505744⟩, ⟨0,4,6574864⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_27 : paths3_27.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 27) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_27_5 : pairedUpper 3 (caseGraph3 27) 5 paths3_27 ≤ 15 := by decide +kernel
theorem regular_3_27_6 : pairedUpper 3 (caseGraph3 27) 6 paths3_27 ≤ 20 := by decide +kernel
theorem regular_3_27_7 : pairedUpper 3 (caseGraph3 27) 7 paths3_27 ≤ 25 := by decide +kernel
def paths3_28 : List (ContactPath 3) := [⟨0,2,6435856⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6636304⟩, ⟨1,2,6436161⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩]
theorem pathsSound3_28 : paths3_28.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 28) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_28_5 : pairedUpper 3 (caseGraph3 28) 5 paths3_28 ≤ 15 := by decide +kernel
theorem regular_3_28_6 : pairedUpper 3 (caseGraph3 28) 6 paths3_28 ≤ 20 := by decide +kernel
theorem regular_3_28_7 : pairedUpper 3 (caseGraph3 28) 7 paths3_28 ≤ 25 := by decide +kernel
def paths3_29 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,4,6574864⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_29 : paths3_29.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 29) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_29_7 : pairedUpper 3 (caseGraph3 29) 7 paths3_29 ≤ 25 := by decide +kernel
def caseGraph4 (i : Nat) : C6Skeleton.Graph := supportBank4[i]!
def paths4_0 : List (ContactPath 4) := [⟨0,2,8546064⟩, ⟨0,3,8602896⟩, ⟨0,5,8733456⟩, ⟨0,6,8790800⟩, ⟨0,7,8864528⟩, ⟨1,2,8533073⟩, ⟨1,3,8595057⟩, ⟨1,6,8811569⟩, ⟨1,7,8872497⟩, ⟨2,3,8591202⟩, ⟨2,4,8671538⟩, ⟨2,5,8722274⟩, ⟨2,6,8810802⟩, ⟨3,4,8680995⟩, ⟨3,5,8734483⟩, ⟨3,7,8865043⟩, ⟨4,6,8810804⟩, ⟨4,7,8872500⟩, ⟨5,6,8790805⟩, ⟨5,7,8864533⟩, ⟨6,7,8852262⟩]
theorem pathsSound4_0 : paths4_0.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 0) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_0_6 : pairedUpper 4 (caseGraph4 0) 6 paths4_0 ≤ 20 := by decide +kernel
theorem regular_4_0_7 : pairedUpper 4 (caseGraph4 0) 7 paths4_0 ≤ 25 := by decide +kernel
theorem regular_4_0_8 : pairedUpper 4 (caseGraph4 0) 8 paths4_0 ≤ 30 := by decide +kernel
theorem regular_4_0_9 : pairedUpper 4 (caseGraph4 0) 9 paths4_0 ≤ 35 := by decide +kernel
theorem regular_4_0_10 : pairedUpper 4 (caseGraph4 0) 10 paths4_0 ≤ 40 := by decide +kernel
theorem regular_4_0_11 : pairedUpper 4 (caseGraph4 0) 11 paths4_0 ≤ 45 := by decide +kernel
theorem regular_4_0_12 : pairedUpper 4 (caseGraph4 0) 12 paths4_0 ≤ 50 := by decide +kernel
theorem regular_4_0_13 : pairedUpper 4 (caseGraph4 0) 13 paths4_0 ≤ 55 := by decide +kernel
theorem regular_4_0_14 : pairedUpper 4 (caseGraph4 0) 14 paths4_0 ≤ 60 := by decide +kernel
theorem regular_4_0_15 : pairedUpper 4 (caseGraph4 0) 15 paths4_0 ≤ 65 := by decide +kernel
theorem regular_4_0_16 : pairedUpper 4 (caseGraph4 0) 16 paths4_0 ≤ 70 := by decide +kernel
theorem regular_4_0_17 : pairedUpper 4 (caseGraph4 0) 17 paths4_0 ≤ 75 := by decide +kernel
theorem regular_4_0_18 : pairedUpper 4 (caseGraph4 0) 18 paths4_0 ≤ 80 := by decide +kernel
theorem regular_4_0_19 : pairedUpper 4 (caseGraph4 0) 19 paths4_0 ≤ 85 := by decide +kernel
def paths4_1 : List (ContactPath 4) := [⟨0,2,8546064⟩, ⟨0,3,8602896⟩, ⟨0,5,8733456⟩, ⟨0,6,8790800⟩, ⟨0,7,8864528⟩, ⟨1,2,8532993⟩, ⟨1,3,8595057⟩, ⟨1,6,8811521⟩, ⟨1,7,8872497⟩, ⟨2,3,8591202⟩, ⟨2,4,8651058⟩, ⟨2,5,8722274⟩, ⟨2,6,8810802⟩, ⟨3,4,8680995⟩, ⟨3,5,8732691⟩, ⟨3,7,8863763⟩, ⟨4,6,8810756⟩, ⟨4,7,8872500⟩, ⟨5,6,8790805⟩, ⟨5,7,8863765⟩, ⟨6,7,8852262⟩]
theorem pathsSound4_1 : paths4_1.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 1) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_1_6 : pairedUpper 4 (caseGraph4 1) 6 paths4_1 ≤ 20 := by decide +kernel
theorem regular_4_1_7 : pairedUpper 4 (caseGraph4 1) 7 paths4_1 ≤ 25 := by decide +kernel
theorem regular_4_1_8 : pairedUpper 4 (caseGraph4 1) 8 paths4_1 ≤ 30 := by decide +kernel
theorem regular_4_1_9 : pairedUpper 4 (caseGraph4 1) 9 paths4_1 ≤ 35 := by decide +kernel
theorem regular_4_1_10 : pairedUpper 4 (caseGraph4 1) 10 paths4_1 ≤ 40 := by decide +kernel
theorem regular_4_1_11 : pairedUpper 4 (caseGraph4 1) 11 paths4_1 ≤ 45 := by decide +kernel
theorem regular_4_1_12 : pairedUpper 4 (caseGraph4 1) 12 paths4_1 ≤ 50 := by decide +kernel
theorem regular_4_1_13 : pairedUpper 4 (caseGraph4 1) 13 paths4_1 ≤ 55 := by decide +kernel
theorem regular_4_1_14 : pairedUpper 4 (caseGraph4 1) 14 paths4_1 ≤ 60 := by decide +kernel
theorem regular_4_1_15 : pairedUpper 4 (caseGraph4 1) 15 paths4_1 ≤ 65 := by decide +kernel
theorem regular_4_1_16 : pairedUpper 4 (caseGraph4 1) 16 paths4_1 ≤ 70 := by decide +kernel
theorem regular_4_1_17 : pairedUpper 4 (caseGraph4 1) 17 paths4_1 ≤ 75 := by decide +kernel
theorem regular_4_1_18 : pairedUpper 4 (caseGraph4 1) 18 paths4_1 ≤ 80 := by decide +kernel
theorem regular_4_1_19 : pairedUpper 4 (caseGraph4 1) 19 paths4_1 ≤ 85 := by decide +kernel
def paths4_2 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8536848⟩, ⟨0,3,8594704⟩, ⟨0,4,8659728⟩, ⟨0,5,8725264⟩, ⟨0,7,8872720⟩, ⟨1,2,8541233⟩, ⟨1,3,8611585⟩, ⟨1,4,8671793⟩, ⟨1,5,8742657⟩, ⟨1,6,8802865⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,5,8721218⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,4,8660243⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8802612⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_2 : paths4_2.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 2) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_2_6 : pairedUpper 4 (caseGraph4 2) 6 paths4_2 ≤ 20 := by decide +kernel
theorem regular_4_2_7 : pairedUpper 4 (caseGraph4 2) 7 paths4_2 ≤ 25 := by decide +kernel
theorem regular_4_2_8 : pairedUpper 4 (caseGraph4 2) 8 paths4_2 ≤ 30 := by decide +kernel
theorem regular_4_2_9 : pairedUpper 4 (caseGraph4 2) 9 paths4_2 ≤ 35 := by decide +kernel
theorem regular_4_2_10 : pairedUpper 4 (caseGraph4 2) 10 paths4_2 ≤ 40 := by decide +kernel
theorem regular_4_2_11 : pairedUpper 4 (caseGraph4 2) 11 paths4_2 ≤ 45 := by decide +kernel
theorem regular_4_2_12 : pairedUpper 4 (caseGraph4 2) 12 paths4_2 ≤ 50 := by decide +kernel
theorem regular_4_2_13 : pairedUpper 4 (caseGraph4 2) 13 paths4_2 ≤ 55 := by decide +kernel
theorem regular_4_2_14 : pairedUpper 4 (caseGraph4 2) 14 paths4_2 ≤ 60 := by decide +kernel
theorem regular_4_2_15 : pairedUpper 4 (caseGraph4 2) 15 paths4_2 ≤ 65 := by decide +kernel
theorem regular_4_2_16 : pairedUpper 4 (caseGraph4 2) 16 paths4_2 ≤ 70 := by decide +kernel
theorem regular_4_2_17 : pairedUpper 4 (caseGraph4 2) 17 paths4_2 ≤ 75 := by decide +kernel
theorem regular_4_2_18 : pairedUpper 4 (caseGraph4 2) 18 paths4_2 ≤ 80 := by decide +kernel
theorem regular_4_2_19 : pairedUpper 4 (caseGraph4 2) 19 paths4_2 ≤ 85 := by decide +kernel
def paths4_3 : List (ContactPath 4) := [⟨0,1,8475424⟩, ⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8614993⟩, ⟨1,4,8680273⟩, ⟨1,5,8729089⟩, ⟨1,6,8811345⟩, ⟨1,7,8860161⟩, ⟨2,3,8605954⟩, ⟨2,4,8671490⟩, ⟨2,5,8728834⟩, ⟨2,6,8802562⟩, ⟨2,7,8859906⟩, ⟨3,4,8679763⟩, ⟨3,5,8734483⟩, ⟨3,6,8810835⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_3 : paths4_3.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 3) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_3_5 : pairedUpper 4 (caseGraph4 3) 5 paths4_3 ≤ 15 := by decide +kernel
theorem regular_4_3_6 : pairedUpper 4 (caseGraph4 3) 6 paths4_3 ≤ 20 := by decide +kernel
theorem regular_4_3_7 : pairedUpper 4 (caseGraph4 3) 7 paths4_3 ≤ 25 := by decide +kernel
theorem regular_4_3_8 : pairedUpper 4 (caseGraph4 3) 8 paths4_3 ≤ 30 := by decide +kernel
theorem regular_4_3_9 : pairedUpper 4 (caseGraph4 3) 9 paths4_3 ≤ 35 := by decide +kernel
theorem regular_4_3_10 : pairedUpper 4 (caseGraph4 3) 10 paths4_3 ≤ 40 := by decide +kernel
theorem regular_4_3_11 : pairedUpper 4 (caseGraph4 3) 11 paths4_3 ≤ 45 := by decide +kernel
theorem regular_4_3_12 : pairedUpper 4 (caseGraph4 3) 12 paths4_3 ≤ 50 := by decide +kernel
theorem regular_4_3_13 : pairedUpper 4 (caseGraph4 3) 13 paths4_3 ≤ 55 := by decide +kernel
theorem regular_4_3_14 : pairedUpper 4 (caseGraph4 3) 14 paths4_3 ≤ 60 := by decide +kernel
theorem regular_4_3_15 : pairedUpper 4 (caseGraph4 3) 15 paths4_3 ≤ 65 := by decide +kernel
theorem regular_4_3_16 : pairedUpper 4 (caseGraph4 3) 16 paths4_3 ≤ 70 := by decide +kernel
theorem regular_4_3_17 : pairedUpper 4 (caseGraph4 3) 17 paths4_3 ≤ 75 := by decide +kernel
theorem regular_4_3_18 : pairedUpper 4 (caseGraph4 3) 18 paths4_3 ≤ 80 := by decide +kernel
theorem regular_4_3_19 : pairedUpper 4 (caseGraph4 3) 19 paths4_3 ≤ 85 := by decide +kernel
def paths4_4 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8536848⟩, ⟨0,3,8602896⟩, ⟨0,4,8659728⟩, ⟨0,5,8733456⟩, ⟨0,7,8872720⟩, ⟨1,2,8533073⟩, ⟨1,3,8611585⟩, ⟨1,4,8672817⟩, ⟨1,5,8742657⟩, ⟨1,6,8803377⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,5,8721218⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8802612⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_4 : paths4_4.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 4) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_4_6 : pairedUpper 4 (caseGraph4 4) 6 paths4_4 ≤ 20 := by decide +kernel
theorem regular_4_4_7 : pairedUpper 4 (caseGraph4 4) 7 paths4_4 ≤ 25 := by decide +kernel
theorem regular_4_4_8 : pairedUpper 4 (caseGraph4 4) 8 paths4_4 ≤ 30 := by decide +kernel
theorem regular_4_4_9 : pairedUpper 4 (caseGraph4 4) 9 paths4_4 ≤ 35 := by decide +kernel
theorem regular_4_4_10 : pairedUpper 4 (caseGraph4 4) 10 paths4_4 ≤ 40 := by decide +kernel
theorem regular_4_4_11 : pairedUpper 4 (caseGraph4 4) 11 paths4_4 ≤ 45 := by decide +kernel
theorem regular_4_4_12 : pairedUpper 4 (caseGraph4 4) 12 paths4_4 ≤ 50 := by decide +kernel
theorem regular_4_4_13 : pairedUpper 4 (caseGraph4 4) 13 paths4_4 ≤ 55 := by decide +kernel
theorem regular_4_4_14 : pairedUpper 4 (caseGraph4 4) 14 paths4_4 ≤ 60 := by decide +kernel
theorem regular_4_4_15 : pairedUpper 4 (caseGraph4 4) 15 paths4_4 ≤ 65 := by decide +kernel
theorem regular_4_4_16 : pairedUpper 4 (caseGraph4 4) 16 paths4_4 ≤ 70 := by decide +kernel
theorem regular_4_4_17 : pairedUpper 4 (caseGraph4 4) 17 paths4_4 ≤ 75 := by decide +kernel
theorem regular_4_4_18 : pairedUpper 4 (caseGraph4 4) 18 paths4_4 ≤ 80 := by decide +kernel
theorem regular_4_4_19 : pairedUpper 4 (caseGraph4 4) 19 paths4_4 ≤ 85 := by decide +kernel
def paths4_5 : List (ContactPath 4) := [⟨0,1,8475424⟩, ⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8615505⟩, ⟨1,4,8672113⟩, ⟨1,5,8729089⟩, ⟨1,6,8811345⟩, ⟨1,7,8860161⟩, ⟨2,3,8605954⟩, ⟨2,4,8671490⟩, ⟨2,5,8728834⟩, ⟨2,6,8802562⟩, ⟨2,7,8859906⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_5 : paths4_5.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 5) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_5_5 : pairedUpper 4 (caseGraph4 5) 5 paths4_5 ≤ 15 := by decide +kernel
theorem regular_4_5_6 : pairedUpper 4 (caseGraph4 5) 6 paths4_5 ≤ 20 := by decide +kernel
theorem regular_4_5_7 : pairedUpper 4 (caseGraph4 5) 7 paths4_5 ≤ 25 := by decide +kernel
theorem regular_4_5_8 : pairedUpper 4 (caseGraph4 5) 8 paths4_5 ≤ 30 := by decide +kernel
theorem regular_4_5_9 : pairedUpper 4 (caseGraph4 5) 9 paths4_5 ≤ 35 := by decide +kernel
theorem regular_4_5_10 : pairedUpper 4 (caseGraph4 5) 10 paths4_5 ≤ 40 := by decide +kernel
theorem regular_4_5_11 : pairedUpper 4 (caseGraph4 5) 11 paths4_5 ≤ 45 := by decide +kernel
theorem regular_4_5_12 : pairedUpper 4 (caseGraph4 5) 12 paths4_5 ≤ 50 := by decide +kernel
theorem regular_4_5_13 : pairedUpper 4 (caseGraph4 5) 13 paths4_5 ≤ 55 := by decide +kernel
theorem regular_4_5_14 : pairedUpper 4 (caseGraph4 5) 14 paths4_5 ≤ 60 := by decide +kernel
theorem regular_4_5_15 : pairedUpper 4 (caseGraph4 5) 15 paths4_5 ≤ 65 := by decide +kernel
theorem regular_4_5_16 : pairedUpper 4 (caseGraph4 5) 16 paths4_5 ≤ 70 := by decide +kernel
theorem regular_4_5_17 : pairedUpper 4 (caseGraph4 5) 17 paths4_5 ≤ 75 := by decide +kernel
theorem regular_4_5_18 : pairedUpper 4 (caseGraph4 5) 18 paths4_5 ≤ 80 := by decide +kernel
theorem regular_4_5_19 : pairedUpper 4 (caseGraph4 5) 19 paths4_5 ≤ 85 := by decide +kernel
def paths4_6 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8537360⟩, ⟨0,3,8611088⟩, ⟨0,4,8659728⟩, ⟨0,5,8741648⟩, ⟨0,7,8872720⟩, ⟨1,2,8533585⟩, ⟨1,3,8611585⟩, ⟨1,4,8672817⟩, ⟨1,5,8742657⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8794452⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_6 : paths4_6.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 6) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_6_6 : pairedUpper 4 (caseGraph4 6) 6 paths4_6 ≤ 20 := by decide +kernel
theorem regular_4_6_7 : pairedUpper 4 (caseGraph4 6) 7 paths4_6 ≤ 25 := by decide +kernel
theorem regular_4_6_8 : pairedUpper 4 (caseGraph4 6) 8 paths4_6 ≤ 30 := by decide +kernel
theorem regular_4_6_9 : pairedUpper 4 (caseGraph4 6) 9 paths4_6 ≤ 35 := by decide +kernel
theorem regular_4_6_10 : pairedUpper 4 (caseGraph4 6) 10 paths4_6 ≤ 40 := by decide +kernel
theorem regular_4_6_11 : pairedUpper 4 (caseGraph4 6) 11 paths4_6 ≤ 45 := by decide +kernel
theorem regular_4_6_12 : pairedUpper 4 (caseGraph4 6) 12 paths4_6 ≤ 50 := by decide +kernel
theorem regular_4_6_13 : pairedUpper 4 (caseGraph4 6) 13 paths4_6 ≤ 55 := by decide +kernel
theorem regular_4_6_14 : pairedUpper 4 (caseGraph4 6) 14 paths4_6 ≤ 60 := by decide +kernel
theorem regular_4_6_15 : pairedUpper 4 (caseGraph4 6) 15 paths4_6 ≤ 65 := by decide +kernel
theorem regular_4_6_16 : pairedUpper 4 (caseGraph4 6) 16 paths4_6 ≤ 70 := by decide +kernel
theorem regular_4_6_17 : pairedUpper 4 (caseGraph4 6) 17 paths4_6 ≤ 75 := by decide +kernel
theorem regular_4_6_18 : pairedUpper 4 (caseGraph4 6) 18 paths4_6 ≤ 80 := by decide +kernel
theorem regular_4_6_19 : pairedUpper 4 (caseGraph4 6) 19 paths4_6 ≤ 85 := by decide +kernel
def paths4_7 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8615505⟩, ⟨1,4,8672113⟩, ⟨1,5,8742705⟩, ⟨1,6,8811345⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_7 : paths4_7.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 7) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_7_5 : pairedUpper 4 (caseGraph4 7) 5 paths4_7 ≤ 15 := by decide +kernel
theorem regular_4_7_6 : pairedUpper 4 (caseGraph4 7) 6 paths4_7 ≤ 20 := by decide +kernel
theorem regular_4_7_7 : pairedUpper 4 (caseGraph4 7) 7 paths4_7 ≤ 25 := by decide +kernel
theorem regular_4_7_8 : pairedUpper 4 (caseGraph4 7) 8 paths4_7 ≤ 30 := by decide +kernel
theorem regular_4_7_9 : pairedUpper 4 (caseGraph4 7) 9 paths4_7 ≤ 35 := by decide +kernel
theorem regular_4_7_10 : pairedUpper 4 (caseGraph4 7) 10 paths4_7 ≤ 40 := by decide +kernel
theorem regular_4_7_11 : pairedUpper 4 (caseGraph4 7) 11 paths4_7 ≤ 45 := by decide +kernel
theorem regular_4_7_12 : pairedUpper 4 (caseGraph4 7) 12 paths4_7 ≤ 50 := by decide +kernel
theorem regular_4_7_13 : pairedUpper 4 (caseGraph4 7) 13 paths4_7 ≤ 55 := by decide +kernel
theorem regular_4_7_14 : pairedUpper 4 (caseGraph4 7) 14 paths4_7 ≤ 60 := by decide +kernel
theorem regular_4_7_15 : pairedUpper 4 (caseGraph4 7) 15 paths4_7 ≤ 65 := by decide +kernel
theorem regular_4_7_16 : pairedUpper 4 (caseGraph4 7) 16 paths4_7 ≤ 70 := by decide +kernel
theorem regular_4_7_17 : pairedUpper 4 (caseGraph4 7) 17 paths4_7 ≤ 75 := by decide +kernel
theorem regular_4_7_18 : pairedUpper 4 (caseGraph4 7) 18 paths4_7 ≤ 80 := by decide +kernel
theorem regular_4_7_19 : pairedUpper 4 (caseGraph4 7) 19 paths4_7 ≤ 85 := by decide +kernel
def paths4_8 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8872720⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8742705⟩, ⟨1,6,8811345⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8852790⟩]
theorem pathsSound4_8 : paths4_8.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 8) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_8_5 : pairedUpper 4 (caseGraph4 8) 5 paths4_8 ≤ 15 := by decide +kernel
theorem regular_4_8_6 : pairedUpper 4 (caseGraph4 8) 6 paths4_8 ≤ 20 := by decide +kernel
theorem regular_4_8_7 : pairedUpper 4 (caseGraph4 8) 7 paths4_8 ≤ 25 := by decide +kernel
theorem regular_4_8_8 : pairedUpper 4 (caseGraph4 8) 8 paths4_8 ≤ 30 := by decide +kernel
theorem regular_4_8_9 : pairedUpper 4 (caseGraph4 8) 9 paths4_8 ≤ 35 := by decide +kernel
theorem regular_4_8_10 : pairedUpper 4 (caseGraph4 8) 10 paths4_8 ≤ 40 := by decide +kernel
theorem regular_4_8_11 : pairedUpper 4 (caseGraph4 8) 11 paths4_8 ≤ 45 := by decide +kernel
theorem regular_4_8_12 : pairedUpper 4 (caseGraph4 8) 12 paths4_8 ≤ 50 := by decide +kernel
theorem regular_4_8_13 : pairedUpper 4 (caseGraph4 8) 13 paths4_8 ≤ 55 := by decide +kernel
theorem regular_4_8_14 : pairedUpper 4 (caseGraph4 8) 14 paths4_8 ≤ 60 := by decide +kernel
theorem regular_4_8_15 : pairedUpper 4 (caseGraph4 8) 15 paths4_8 ≤ 65 := by decide +kernel
theorem regular_4_8_16 : pairedUpper 4 (caseGraph4 8) 16 paths4_8 ≤ 70 := by decide +kernel
theorem regular_4_8_17 : pairedUpper 4 (caseGraph4 8) 17 paths4_8 ≤ 75 := by decide +kernel
theorem regular_4_8_18 : pairedUpper 4 (caseGraph4 8) 18 paths4_8 ≤ 80 := by decide +kernel
theorem regular_4_8_19 : pairedUpper 4 (caseGraph4 8) 19 paths4_8 ≤ 85 := by decide +kernel
def paths4_9 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8746545⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,5,8742675⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8868150⟩]
theorem pathsSound4_9 : paths4_9.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 9) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_9_5 : pairedUpper 4 (caseGraph4 9) 5 paths4_9 ≤ 15 := by decide +kernel
theorem regular_4_9_6 : pairedUpper 4 (caseGraph4 9) 6 paths4_9 ≤ 20 := by decide +kernel
theorem regular_4_9_7 : pairedUpper 4 (caseGraph4 9) 7 paths4_9 ≤ 25 := by decide +kernel
theorem regular_4_9_8 : pairedUpper 4 (caseGraph4 9) 8 paths4_9 ≤ 30 := by decide +kernel
theorem regular_4_9_9 : pairedUpper 4 (caseGraph4 9) 9 paths4_9 ≤ 35 := by decide +kernel
theorem regular_4_9_10 : pairedUpper 4 (caseGraph4 9) 10 paths4_9 ≤ 40 := by decide +kernel
theorem regular_4_9_11 : pairedUpper 4 (caseGraph4 9) 11 paths4_9 ≤ 45 := by decide +kernel
theorem regular_4_9_12 : pairedUpper 4 (caseGraph4 9) 12 paths4_9 ≤ 50 := by decide +kernel
theorem regular_4_9_13 : pairedUpper 4 (caseGraph4 9) 13 paths4_9 ≤ 55 := by decide +kernel
theorem regular_4_9_14 : pairedUpper 4 (caseGraph4 9) 14 paths4_9 ≤ 60 := by decide +kernel
theorem regular_4_9_15 : pairedUpper 4 (caseGraph4 9) 15 paths4_9 ≤ 65 := by decide +kernel
theorem regular_4_9_16 : pairedUpper 4 (caseGraph4 9) 16 paths4_9 ≤ 70 := by decide +kernel
theorem regular_4_9_17 : pairedUpper 4 (caseGraph4 9) 17 paths4_9 ≤ 75 := by decide +kernel
theorem regular_4_9_18 : pairedUpper 4 (caseGraph4 9) 18 paths4_9 ≤ 80 := by decide +kernel
theorem regular_4_9_19 : pairedUpper 4 (caseGraph4 9) 19 paths4_9 ≤ 85 := by decide +kernel
def paths4_10 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8746545⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8741170⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8672787⟩, ⟨3,5,8746515⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8868630⟩]
theorem pathsSound4_10 : paths4_10.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 10) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_10_5 : pairedUpper 4 (caseGraph4 10) 5 paths4_10 ≤ 15 := by decide +kernel
theorem regular_4_10_6 : pairedUpper 4 (caseGraph4 10) 6 paths4_10 ≤ 20 := by decide +kernel
theorem regular_4_10_7 : pairedUpper 4 (caseGraph4 10) 7 paths4_10 ≤ 25 := by decide +kernel
theorem regular_4_10_8 : pairedUpper 4 (caseGraph4 10) 8 paths4_10 ≤ 30 := by decide +kernel
theorem regular_4_10_9 : pairedUpper 4 (caseGraph4 10) 9 paths4_10 ≤ 35 := by decide +kernel
theorem regular_4_10_10 : pairedUpper 4 (caseGraph4 10) 10 paths4_10 ≤ 40 := by decide +kernel
theorem regular_4_10_11 : pairedUpper 4 (caseGraph4 10) 11 paths4_10 ≤ 45 := by decide +kernel
theorem regular_4_10_12 : pairedUpper 4 (caseGraph4 10) 12 paths4_10 ≤ 50 := by decide +kernel
theorem regular_4_10_13 : pairedUpper 4 (caseGraph4 10) 13 paths4_10 ≤ 55 := by decide +kernel
theorem regular_4_10_14 : pairedUpper 4 (caseGraph4 10) 14 paths4_10 ≤ 60 := by decide +kernel
theorem regular_4_10_15 : pairedUpper 4 (caseGraph4 10) 15 paths4_10 ≤ 65 := by decide +kernel
theorem regular_4_10_16 : pairedUpper 4 (caseGraph4 10) 16 paths4_10 ≤ 70 := by decide +kernel
theorem regular_4_10_17 : pairedUpper 4 (caseGraph4 10) 17 paths4_10 ≤ 75 := by decide +kernel
theorem regular_4_10_18 : pairedUpper 4 (caseGraph4 10) 18 paths4_10 ≤ 80 := by decide +kernel
theorem regular_4_10_19 : pairedUpper 4 (caseGraph4 10) 19 paths4_10 ≤ 85 := by decide +kernel
def paths4_11 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8614993⟩, ⟨1,4,8680273⟩, ⟨1,5,8734513⟩, ⟨1,6,8811345⟩, ⟨1,7,8865073⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8679763⟩, ⟨3,5,8734483⟩, ⟨3,6,8810835⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_11 : paths4_11.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 11) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_11_5 : pairedUpper 4 (caseGraph4 11) 5 paths4_11 ≤ 15 := by decide +kernel
theorem regular_4_11_6 : pairedUpper 4 (caseGraph4 11) 6 paths4_11 ≤ 20 := by decide +kernel
theorem regular_4_11_7 : pairedUpper 4 (caseGraph4 11) 7 paths4_11 ≤ 25 := by decide +kernel
theorem regular_4_11_8 : pairedUpper 4 (caseGraph4 11) 8 paths4_11 ≤ 30 := by decide +kernel
theorem regular_4_11_9 : pairedUpper 4 (caseGraph4 11) 9 paths4_11 ≤ 35 := by decide +kernel
theorem regular_4_11_10 : pairedUpper 4 (caseGraph4 11) 10 paths4_11 ≤ 40 := by decide +kernel
theorem regular_4_11_11 : pairedUpper 4 (caseGraph4 11) 11 paths4_11 ≤ 45 := by decide +kernel
theorem regular_4_11_12 : pairedUpper 4 (caseGraph4 11) 12 paths4_11 ≤ 50 := by decide +kernel
theorem regular_4_11_13 : pairedUpper 4 (caseGraph4 11) 13 paths4_11 ≤ 55 := by decide +kernel
theorem regular_4_11_14 : pairedUpper 4 (caseGraph4 11) 14 paths4_11 ≤ 60 := by decide +kernel
theorem regular_4_11_15 : pairedUpper 4 (caseGraph4 11) 15 paths4_11 ≤ 65 := by decide +kernel
theorem regular_4_11_16 : pairedUpper 4 (caseGraph4 11) 16 paths4_11 ≤ 70 := by decide +kernel
theorem regular_4_11_17 : pairedUpper 4 (caseGraph4 11) 17 paths4_11 ≤ 75 := by decide +kernel
theorem regular_4_11_18 : pairedUpper 4 (caseGraph4 11) 18 paths4_11 ≤ 80 := by decide +kernel
theorem regular_4_11_19 : pairedUpper 4 (caseGraph4 11) 19 paths4_11 ≤ 85 := by decide +kernel
def paths4_12 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,3,8614993⟩, ⟨1,4,8680753⟩, ⟨1,5,8734513⟩, ⟨1,6,8811825⟩, ⟨1,7,8865073⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8680723⟩, ⟨3,5,8734483⟩, ⟨3,6,8811795⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_12 : paths4_12.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 12) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_12_5 : pairedUpper 4 (caseGraph4 12) 5 paths4_12 ≤ 15 := by decide +kernel
theorem regular_4_12_6 : pairedUpper 4 (caseGraph4 12) 6 paths4_12 ≤ 20 := by decide +kernel
theorem regular_4_12_7 : pairedUpper 4 (caseGraph4 12) 7 paths4_12 ≤ 25 := by decide +kernel
theorem regular_4_12_8 : pairedUpper 4 (caseGraph4 12) 8 paths4_12 ≤ 30 := by decide +kernel
theorem regular_4_12_9 : pairedUpper 4 (caseGraph4 12) 9 paths4_12 ≤ 35 := by decide +kernel
theorem regular_4_12_10 : pairedUpper 4 (caseGraph4 12) 10 paths4_12 ≤ 40 := by decide +kernel
theorem regular_4_12_11 : pairedUpper 4 (caseGraph4 12) 11 paths4_12 ≤ 45 := by decide +kernel
theorem regular_4_12_12 : pairedUpper 4 (caseGraph4 12) 12 paths4_12 ≤ 50 := by decide +kernel
theorem regular_4_12_13 : pairedUpper 4 (caseGraph4 12) 13 paths4_12 ≤ 55 := by decide +kernel
theorem regular_4_12_14 : pairedUpper 4 (caseGraph4 12) 14 paths4_12 ≤ 60 := by decide +kernel
theorem regular_4_12_15 : pairedUpper 4 (caseGraph4 12) 15 paths4_12 ≤ 65 := by decide +kernel
theorem regular_4_12_16 : pairedUpper 4 (caseGraph4 12) 16 paths4_12 ≤ 70 := by decide +kernel
theorem regular_4_12_17 : pairedUpper 4 (caseGraph4 12) 17 paths4_12 ≤ 75 := by decide +kernel
theorem regular_4_12_18 : pairedUpper 4 (caseGraph4 12) 18 paths4_12 ≤ 80 := by decide +kernel
theorem regular_4_12_19 : pairedUpper 4 (caseGraph4 12) 19 paths4_12 ≤ 85 := by decide +kernel
def paths4_13 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,3,8615505⟩, ⟨1,4,8673073⟩, ⟨1,5,8742705⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,5,8742675⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_13 : paths4_13.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 13) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_13_5 : pairedUpper 4 (caseGraph4 13) 5 paths4_13 ≤ 15 := by decide +kernel
theorem regular_4_13_6 : pairedUpper 4 (caseGraph4 13) 6 paths4_13 ≤ 20 := by decide +kernel
theorem regular_4_13_7 : pairedUpper 4 (caseGraph4 13) 7 paths4_13 ≤ 25 := by decide +kernel
theorem regular_4_13_8 : pairedUpper 4 (caseGraph4 13) 8 paths4_13 ≤ 30 := by decide +kernel
theorem regular_4_13_9 : pairedUpper 4 (caseGraph4 13) 9 paths4_13 ≤ 35 := by decide +kernel
theorem regular_4_13_10 : pairedUpper 4 (caseGraph4 13) 10 paths4_13 ≤ 40 := by decide +kernel
theorem regular_4_13_11 : pairedUpper 4 (caseGraph4 13) 11 paths4_13 ≤ 45 := by decide +kernel
theorem regular_4_13_12 : pairedUpper 4 (caseGraph4 13) 12 paths4_13 ≤ 50 := by decide +kernel
theorem regular_4_13_13 : pairedUpper 4 (caseGraph4 13) 13 paths4_13 ≤ 55 := by decide +kernel
theorem regular_4_13_14 : pairedUpper 4 (caseGraph4 13) 14 paths4_13 ≤ 60 := by decide +kernel
theorem regular_4_13_15 : pairedUpper 4 (caseGraph4 13) 15 paths4_13 ≤ 65 := by decide +kernel
theorem regular_4_13_16 : pairedUpper 4 (caseGraph4 13) 16 paths4_13 ≤ 70 := by decide +kernel
theorem regular_4_13_17 : pairedUpper 4 (caseGraph4 13) 17 paths4_13 ≤ 75 := by decide +kernel
theorem regular_4_13_18 : pairedUpper 4 (caseGraph4 13) 18 paths4_13 ≤ 80 := by decide +kernel
theorem regular_4_13_19 : pairedUpper 4 (caseGraph4 13) 19 paths4_13 ≤ 85 := by decide +kernel
def paths4_14 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8811280⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,4,8673073⟩, ⟨1,6,8811825⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8810802⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,6,8811795⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩]
theorem pathsSound4_14 : paths4_14.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 14) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_14_5 : pairedUpper 4 (caseGraph4 14) 5 paths4_14 ≤ 15 := by decide +kernel
theorem regular_4_14_6 : pairedUpper 4 (caseGraph4 14) 6 paths4_14 ≤ 20 := by decide +kernel
theorem regular_4_14_7 : pairedUpper 4 (caseGraph4 14) 7 paths4_14 ≤ 25 := by decide +kernel
theorem regular_4_14_8 : pairedUpper 4 (caseGraph4 14) 8 paths4_14 ≤ 30 := by decide +kernel
theorem regular_4_14_9 : pairedUpper 4 (caseGraph4 14) 9 paths4_14 ≤ 35 := by decide +kernel
theorem regular_4_14_10 : pairedUpper 4 (caseGraph4 14) 10 paths4_14 ≤ 40 := by decide +kernel
theorem regular_4_14_11 : pairedUpper 4 (caseGraph4 14) 11 paths4_14 ≤ 45 := by decide +kernel
theorem regular_4_14_12 : pairedUpper 4 (caseGraph4 14) 12 paths4_14 ≤ 50 := by decide +kernel
theorem regular_4_14_13 : pairedUpper 4 (caseGraph4 14) 13 paths4_14 ≤ 55 := by decide +kernel
theorem regular_4_14_14 : pairedUpper 4 (caseGraph4 14) 14 paths4_14 ≤ 60 := by decide +kernel
theorem regular_4_14_15 : pairedUpper 4 (caseGraph4 14) 15 paths4_14 ≤ 65 := by decide +kernel
theorem regular_4_14_16 : pairedUpper 4 (caseGraph4 14) 16 paths4_14 ≤ 70 := by decide +kernel
theorem regular_4_14_17 : pairedUpper 4 (caseGraph4 14) 17 paths4_14 ≤ 75 := by decide +kernel
theorem regular_4_14_18 : pairedUpper 4 (caseGraph4 14) 18 paths4_14 ≤ 80 := by decide +kernel
theorem regular_4_14_19 : pairedUpper 4 (caseGraph4 14) 19 paths4_14 ≤ 85 := by decide +kernel
end C6Skeleton.ContactMask
