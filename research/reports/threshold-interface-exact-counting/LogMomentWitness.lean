namespace LogMomentWitness

def positiveSide : List (Int × Int) := [(1, 157576297900204731073875148800), (8, -19805319623308489649867980800), (128, 7603439106439327207206150), (256, -473799661789714000690950), (384, 40087913913956999440350), (512, -2113603292657150511525)]
def signedMeasure := positiveSide.flatMap (fun (x,w) => [(x,w),(-x,-w)])
def moment (j : Nat) : Int := (signedMeasure.map (fun (x,w) => w*x^j)).sum
def positiveSignedMass : Int := (positiveSide.map Prod.snd).sum
def jordanMass : Nat := (positiveSide.map (fun (_,w) => w.natAbs)).sum

theorem ten_moments_match : moment 0 = 0 ∧ moment 1 = 0 ∧ moment 2 = 0 ∧ moment 3 = 0 ∧ moment 4 = 0 ∧ moment 5 = 0 ∧ moment 6 = 0 ∧ moment 7 = 0 ∧ moment 8 = 0 ∧ moment 9 = 0 ∧ moment 10 = 0 := by decide
theorem moment_eleven_differs : moment 11 ≠ 0 := by decide
theorem gap_gt_three_fifths : 5 * positiveSignedMass > 3 * (Int.ofNat jordanMass) := by decide

def columns : List Nat := [1, 2, 4, 8, 15, 3, 5, 9, 14, 6, 10, 13, 7, 11, 12, 1, 2, 4, 8, 15, 3, 5, 9, 14, 6, 10, 13, 7, 11, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pairing (u v : Nat) : Nat := ((List.range 4).filter (fun i => u.testBit i && v.testBit i)).length % 2
def wt (u : Nat) : Nat := (columns.map (pairing u)).sum
theorem code_length : columns.length = 64 := by decide
theorem every_column_nonzero : columns.all (fun v => (v > 0) && (v < 16)) = true := by decide
theorem minimum_distance_ge_16 :
    (List.range 15).all (fun u => wt (u+1) >= 16) = true := by decide

#print axioms ten_moments_match
#print axioms moment_eleven_differs
#print axioms gap_gt_three_fifths
#print axioms code_length
#print axioms every_column_nonzero
#print axioms minimum_distance_ge_16

end LogMomentWitness
