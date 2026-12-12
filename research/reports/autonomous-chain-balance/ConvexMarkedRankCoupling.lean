import Lean
namespace ConvexMarkedRankCoupling

def insertRank (p r : Nat) : Nat := if r ≤ p then r else r+1

theorem reinsert_one (p r r' : Nat) (h : r' ≤ r+1) :
    insertRank (p+1) r' ≤ insertRank p r + 1 := by
  unfold insertRank
  split <;> split <;> omega

def insertMany : List Nat → Nat → Nat
  | [], r => r
  | p :: ps, r => insertMany ps (insertRank p r)

theorem reinsert_many (ps : List Nat) (r r' : Nat) (h : r' ≤ r+1) :
    insertMany (ps.map Nat.succ) r' ≤ insertMany ps r + 1 := by
  induction ps generalizing r r' with
  | nil => simpa [insertMany] using h
  | cons p ps ih =>
    simp only [List.map_cons, insertMany]
    apply ih
    exact reinsert_one p r r' h

theorem relative_rank (a a' k k' : Nat) (ha : a' ≤ a+1) (hk : k'=k+1) :
    (a' : Int) - (k' : Int) ≤ (a : Int) - (k : Int) := by omega

#print axioms reinsert_one
#print axioms reinsert_many
#print axioms relative_rank
end ConvexMarkedRankCoupling
