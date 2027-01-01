import MathProofs.DyadicRank.StoredNetCross

/-! Width is the sum of actual outgoing pivot counts on the
path. The global rank cap is used only to bound the generated net. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredJet (Site)
open StoredBuild (Carry child Outside)
open Route (Input)
variable {n p q b D : ℕ}

def tree (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) :
    ℕ → List (Fin n) → ℕ → Carry n (Site n p) → Net (Site n p) Unit
  | 0, _, _, _ => scalar (.lit 0)
  | d+1, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := StoredBuild.factors (Site n p) q b N s t
    let c := StoredBuild.factors (Site n p) q b N t s
    let l := tree q b N d (left vs) (k+a.length) (child N t C a)
    let r := tree q b N d (right vs) (k+c.length) (child N s C c)
    plus (plus (plus l r) (cross q b N s t k C a)) (cross q b N t s k C c)

def treePrice (N : Input n) (p D b d : ℕ) (vs : List (Fin n)) :=
  StoredFast.work p D b d vs.length (∑ x ∈ vs.toFinset, costRow N b p x)

theorem price_step (N : Input n) (b d : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (hp : 3 ≤ p) (hd : 1 ≤ D) :
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    treePrice N p D b d (left vs) + treePrice N p D b d (right vs) + 1 +
      crossPrice N s t p D b + 1 + crossPrice N t s p D b + 1 ≤
      treePrice N p D b (d+1) vs := by
  obtain ⟨hl,hr,hj⟩ := shores hn
  dsimp only [treePrice,crossPrice]
  rw [Hier.partition vs,Finset.sum_union hj,← StoredCut.sizes vs hn,
    ← List.toFinset_card_of_nodup hl,← List.toFinset_card_of_nodup hr]
  exact StoredFast.work_step _ _ _ _ _ _ _ _ hd hp

theorem tree_base [Fact q.Prime] (N : Input n) (b k : ℕ) (vs : List (Fin n))
    (C : Carry n (Site n p)) (hp : 3 ≤ p) (hd : 1 ≤ D) (hl : vs.length ≤ 2^0) :
    (tree q b N 0 vs k C).Valid (Coeff q) ∧
    (tree q b N 0 vs k C).cost ≤ 20*treePrice N p D b 0 vs ∧
    ∀ v : Site n p → Coeff q, Outside N v vs.toFinset k C →
      (tree q b N 0 vs k C).eval v () = rect (terms N v) vs.toFinset vs.toFinset := by
  rw [tree,scalar_cost]
  refine ⟨scalar_valid _ _ (Or.inl rfl),?_,?_⟩
  · have ht : 1 ≤ MomentGrid.rankScale D p * StoredFast.rate p b :=
      Nat.mul_pos (MomentGrid.scale_pos hd hp) (by unfold StoredFast.rate; omega)
    simp only [Tape.Formula.size,treePrice,StoredFast.work,StoredFast.treeCost,mul_zero,
      zero_mul,zero_add,pow_zero,mul_one]
    omega
  · intro v _
    have hs := vs.toFinset_card_le.trans (show vs.length ≤ 1 by simpa using hl)
    rw [scalar_eval,Tape.Formula.value,Int.cast_zero,rect]
    symm
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp [terms,StoredJet.ends,Finset.card_le_one.mp hs x hx y hy]

end DyadicRank.StoredNet
