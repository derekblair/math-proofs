import TreedepthActualGadget
import TreedepthPosetHeight

namespace TreedepthActualHeight
set_option linter.unnecessarySeqFocus false
open TreedepthActualGadget
variable {V E : Type*} {r : ℕ}

def dagRank (S : LeafTypes V E r) : Node S → ℕ
  | ⟨.inl (.inl _), i⟩ =>
      if i.val < r+3 then 3*i.val
      else if i.val = r+3 then 3*(r+2)+4 else 3*(i.val-(r+4))+2
  | ⟨.inl (.inr (.inl _)), _⟩ => 3*(r+2)+2
  | ⟨.inl (.inr (.inr (.inl _))), _⟩ => 3*(r+1)+2
  | ⟨.inl (.inr (.inr (.inr _))), _⟩ => 3*r+2
  | ⟨.inr (.stick j _), _⟩ => 3*j.val+1
  | ⟨.inr (.color j _), _⟩ => 3*j.val+1
  | ⟨.inr (.vertex _ _), _⟩ => 3*r+1
  | ⟨.inr (.edge _ _), _⟩ => 3*(r+1)+1
  | ⟨.inr (.lower _ _), _⟩ => 3*(r+2)+1
  | ⟨.inr (.pair _ _ _), _⟩ => 3*(r+2)+3

@[simp] theorem rank_anchor (S : LeafTypes V E r) (i : Fin (r+4)) :
    dagRank S (anchor S i) = if i.val < r+3 then 3*i.val else 3*(r+2)+4 := by
  simp only [anchor, globalTag, dagRank]
  have h := i.isLt
  split_ifs <;> omega

@[simp] theorem rank_colorTop (S : LeafTypes V E r) (i : Fin r) :
    dagRank S (colorTop S i) = 3*i.val+2 := by
  simp only [colorTop, globalTag, dagRank]
  split_ifs <;> omega

@[simp] theorem rank_vertexTop (S : LeafTypes V E r) (v : V) :
    dagRank S (vertexTop S v) = 3*r+2 := rfl

@[simp] theorem rank_edgeTop (S : LeafTypes V E r) (e : E) :
    dagRank S (edgeTop S e) = 3*(r+1)+2 := rfl

@[simp] theorem rank_upper (S : LeafTypes V E r) (v : V) (i : Fin r) :
    dagRank S (upper S v i) = 3*(r+2)+2 := rfl

@[simp] theorem rank_pendant (S : LeafTypes V E r) (x : Leaf S) :
    dagRank S (pendant S x) =
      match x with
      | .stick j _ | .color j _ => 3*j.val+1
      | .vertex _ _ => 3*r+1
      | .edge _ _ => 3*(r+1)+1
      | .lower _ _ => 3*(r+2)+1
      | .pair _ _ _ => 3*(r+2)+3 := by cases x <;> rfl

theorem ranks_generator (S : LeafTypes V E r) (l t : E → V) {a b : Node S}
    (edge : Arc S l t a b) : dagRank S a < dagRank S b := by
  cases edge <;> simp only [rank_anchor, rank_pendant, rank_colorTop,
    rank_vertexTop, rank_edgeTop, rank_upper] <;>
      (try split_ifs) <;> omega

theorem graphRank_bound (S : LeafTypes V E r) (x : Node S) :
    dagRank S x ≤ 3*r+10 := by
  rcases x with ⟨c,i⟩
  rcases c with (g|x)
  · rcases g with (u|ev)
    · have hi : i.val < 2*r+4 := i.isLt
      simp only [dagRank]
      (try split_ifs) <;> omega
    · rcases ev with (v|e)
      · simp [dagRank]; omega
      · cases e <;> simp [dagRank] <;> omega
  · cases x <;> simp [dagRank] <;> omega

theorem finite_chain_bound (S : LeafTypes V E r) (l t : E → V) {m : ℕ}
    (word : Fin m → Node S)
    (chain : ∀ ⦃i j⦄, i < j → Relation.TransGen (Arc S l t) (word i) (word j)) :
    m ≤ 3*r+11 := by
  exact TreedepthPosetHeight.height_of_bounded_rank (Arc S l t) (dagRank S) (3*r+10)
    (ranks_generator S l t) (graphRank_bound S) word chain

#print axioms ranks_generator
#print axioms finite_chain_bound
end TreedepthActualHeight
