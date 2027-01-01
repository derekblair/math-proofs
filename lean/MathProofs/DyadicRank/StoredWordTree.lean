import MathProofs.DyadicRank.StoredWordRun

/-! Each merge sees exactly the IDs returned by its two children.
Only IDs and the cumulative column count survive a merge. -/
noncomputable section
namespace DyadicRank.StoredWord
variable {I J : Type} [LinearOrder I] [LinearOrder J] {q b : ℕ} [Fact q.Prime]

def tree (b q : ℕ) (R : I → Finset J) : ℕ → List I → Finset I × ℕ
  | 0, vs => keep b q R vs.toFinset
  | d+1, vs =>
    let l := tree b q R d (left vs)
    let r := tree b q R d (right vs)
    let a := keep b q R (l.1 ∪ r.1)
    (a.1,a.2+(l.2+r.2))

theorem tree_spec (hq : q ≤ 2^b) (R : I → Finset J) (d : ℕ) (vs : List I) :
    let a := StoredPivot.tree (ZMod q) R d vs
    (tree b q R d vs).1 = a.ids ∧
    (tree b q R d vs).2 ≤ StoredPivot.bill (ZMod q) R a * rate b := by
  induction d generalizing vs with
  | zero =>
    simpa [tree,StoredPivot.tree,StoredPivot.bill] using keep_spec hq R vs.toFinset
  | succ d ih =>
    obtain ⟨el,cl⟩ := ih (left vs)
    obtain ⟨er,cr⟩ := ih (right vs)
    let l := StoredPivot.tree (ZMod q) R d (left vs)
    let r := StoredPivot.tree (ZMod q) R d (right vs)
    obtain ⟨ea,ca⟩ := keep_spec hq R (l.ids ∪ r.ids)
    simp only [tree,el,er,StoredPivot.tree,StoredPivot.bill,List.map_cons,
      List.map_append,List.sum_cons,List.sum_append,add_mul]
    exact ⟨ea,Nat.add_le_add ca (Nat.add_le_add cl cr)⟩

def plan [Fintype I] (b q : ℕ) (R : I → Finset J) :=
  tree b q R (Nat.clog 2 (Fintype.card I)) (StoredPivot.order I)

theorem plan_spec [Fintype I] (hq : q ≤ 2^b) (R : I → Finset J) :
    (plan b q R).1 = (StoredPivot.plan (ZMod q) R).ids ∧
    (plan b q R).2 ≤ StoredPivot.bill (ZMod q) R (StoredPivot.plan (ZMod q) R) * rate b :=
  tree_spec hq R _ _

end DyadicRank.StoredWord
