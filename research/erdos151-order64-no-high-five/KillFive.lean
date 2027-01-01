namespace KillFive
/-- Five kept active common neighbors give the strict final
one-unit slack in the sum of the two augmented color degrees. -/
theorem no_56_residual (n act kept red blue total : Nat)
    (hN : n = 56) (hAct : 13 ≤ act) (hProt : 5 ≤ kept)
    (hRed : 283 ≤ red) (hBlue : 283 ≤ blue)
    (degree_cap : total + 7*act + 2*kept ≤ 22*n)
    (handshake : total = 2*red + 2*blue) : False := by omega

theorem slack : 56*22 - 13*7 - 5*2 = 1131 ∧ 4*283 = 1132 := by decide

#print axioms no_56_residual
#print axioms slack
end KillFive
