namespace AgrawalIV1.JointCover
open Real BinomialAngularKL
theorem compact_guard {n : ℕ} {a p : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1/6) (hp : 0 < p) (hp1 : p < 1)
    (hs : max (sqrt (a*n)*angle p) (sqrt (a*n)*(π/2-angle p)) ≤ 3) :
    guard n a p < 2 := compact_of_cert compact_check hn ha ha1 hp hp1 hs
#print axioms compact_guard
end AgrawalIV1.JointCover
