import CliqueCert
namespace SidonClique
def q8Forbidden (s d : ℕ) : Bool :=
 (List.range 9).any (fun i => d == (if s.testBit i then 8*(i+1) else i+1))
def q8Adj (s x y : ℕ) : Bool := !(q8Forbidden s (max x y - min x y))
def q8Candidates (s : ℕ) : List ℕ :=
 (List.range 79).filter (fun x => decide (x ≠ 0) && q8Adj s 0 x)
end SidonClique

