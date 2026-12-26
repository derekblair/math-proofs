import SharpKLFiniteFastLog

namespace SharpKL
open scoped BigOperators

def countLogFold48 (n j : Nat) : Nat × Nat :=
  if j=0 then (0,0) else logFoldDirected48 n j 128

theorem countLogFold48_eq (n j : Nat) : countLogFold48 n j=countLog48 n j := by
  simp only [countLogFold48,countLog48,logFoldDirected48_eq]

def scoreBoundsFold48 (n k P Q : Nat) : Int × Int :=
  let l := n-k
  let A := logFoldDirected48 Q P 128
  let B := logFoldDirected48 Q (Q-P) 128
  let C := countLogFold48 n k
  let D := countLogFold48 n l
  ((k : Int)*A.1 + (l : Int)*B.1 - (k : Int)*C.2 - (l : Int)*D.2,
   (k : Int)*A.2 + (l : Int)*B.2 - (k : Int)*C.1 - (l : Int)*D.1)

theorem scoreBoundsFold48_eq (n k P Q : Nat) : scoreBoundsFold48 n k P Q=scoreBounds48 n k P Q := by
  simp only [scoreBoundsFold48,scoreBounds48,logFoldDirected48_eq,countLogFold48_eq]

def inwardFiniteLoFold (M k P Q : ℕ) : ℕ :=
  if P≤k*Q then roundScoreLo18 (scoreBoundsFold48 M k P (M*Q)).1 else 0

def inwardFiniteHiFold (m k P Q : ℕ) : ℕ :=
  let l := max m (k+1)
  roundScoreHi18 (scoreBoundsFold48 l k P (l*Q)).2

def inwardFiniteBandFold18 (m M k P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  bandCap18 (A₀*inwardFiniteLoFold M k P₁ Q) (A₁*inwardFiniteHiFold m k P₀ Q)

def inwardFiniteAtomLoFold (m P Q : ℕ) : ℕ :=
  if 2*P≤m*Q then roundScoreLo18 (scoreBoundsFold48 m m P (m*Q)).1
  else roundScoreLo18 ((m*(logFoldDirected48 2 1 1).1:ℕ):Int)

def inwardFiniteAtomFold18 (m M P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  bandCap18 (A₀*inwardFiniteAtomLoFold m P₁ Q)
    (A₁*roundScoreHi18 (scoreBoundsFold48 M M P₀ (M*Q)).2)

def inwardFiniteCoreFold18 (m M P₀ P₁ Q A₀ A₁ k : ℕ) : ℕ :=
  if P₀<k*Q then inwardFiniteWeight18 m k*inwardFiniteBandFold18 m M k P₀ P₁ Q A₀ A₁ else 0

def inwardFiniteNumerFold18 (m M P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  2*rootRat18 A₁ tiltScale17*(∑ k ∈ Finset.range M, inwardFiniteCoreFold18 m M P₀ P₁ Q A₀ A₁ k
    )+2*rootRat18 A₁ tiltScale17*(capScale18*inwardFiniteAtomFold18 m M P₀ P₁ Q A₀ A₁)

theorem inwardFiniteNumerFold18_eq (m M P₀ P₁ Q A₀ A₁ : ℕ) :
    inwardFiniteNumerFold18 m M P₀ P₁ Q A₀ A₁=inwardFiniteNumer18 m M P₀ P₁ Q A₀ A₁ := by
  simp only [inwardFiniteNumerFold18,inwardFiniteCoreFold18,inwardFiniteBandFold18,
    inwardFiniteLoFold,inwardFiniteHiFold,inwardFiniteAtomFold18,inwardFiniteAtomLoFold,
    inwardFiniteNumer18,inwardFiniteCore18,inwardFiniteBand18,inwardFiniteLo,inwardFiniteHi,
    inwardFiniteAtom18,inwardFiniteAtomLo,scoreBoundsFold48_eq,logFoldDirected48_eq]

def InwardFiniteBox.evalFold (b : InwardFiniteBox) : ℕ :=
  inwardFiniteNumerFold18 b.nLo b.nHi (b.qLo/b.g) (b.clippedHi/b.g) (2^54/b.g) b.aLo b.aHi

def InwardFiniteBox.LeafDecFold (b : InwardFiniteBox) : Prop :=
  0<b.nLo ∧ b.nHi≤2^129 ∧ b.nHi*(2^54/b.g)≤2^129 ∧
  0<b.qLo/b.g ∧ 0<b.clippedHi/b.g ∧ 0<2^54/b.g ∧
  10000*b.evalFold≤7357*capScale18^3

instance (b : InwardFiniteBox) : Decidable b.LeafDecFold := by
  unfold InwardFiniteBox.LeafDecFold
  infer_instance

def InwardFiniteTree.checkFold : InwardFiniteTree → InwardFiniteBox → Bool
  | .leaf,b => decide b.LeafDecFold
  | .skip,b => decide (b.nHi*2^53<b.qLo)
  | .splitN m l r,b => l.checkFold {b with nHi:=m} && r.checkFold {b with nLo:=m+1}
  | .splitQ m l r,b => l.checkFold {b with qHi:=m} && r.checkFold {b with qLo:=m}
  | .splitA m l r,b => l.checkFold {b with aHi:=m} && r.checkFold {b with aLo:=m}

private theorem inward_finite_leaf_Fold_sound {b : InwardFiniteBox} (h : b.LeafDecFold) :
    b.Certified := by
  apply inward_finite_leaf_sound
  simpa only [InwardFiniteBox.LeafDecFold,InwardFiniteBox.LeafDec,InwardFiniteBox.evalFold,
    InwardFiniteBox.eval,inwardFiniteNumerFold18_eq] using h

theorem inward_finite_tree_Fold_sound (t : InwardFiniteTree) {b : InwardFiniteBox}
    (h : t.checkFold b=true) : b.Certified := by
  induction t generalizing b with
  | leaf => exact inward_finite_leaf_Fold_sound (of_decide_eq_true h)
  | skip => exact inward_finite_skip_sound (of_decide_eq_true h)
  | splitN m l r il ir =>
    simp only [InwardFiniteTree.checkFold,Bool.and_eq_true] at h
    exact inward_finite_splitN (m:=m) (il h.1) (ir h.2)
  | splitQ m l r il ir =>
    simp only [InwardFiniteTree.checkFold,Bool.and_eq_true] at h
    exact inward_finite_splitQ (m:=m) (il h.1) (ir h.2)
  | splitA m l r il ir =>
    simp only [InwardFiniteTree.checkFold,Bool.and_eq_true] at h
    exact inward_finite_splitA (m:=m) (il h.1) (ir h.2)

#print axioms inward_finite_tree_Fold_sound
end SharpKL
