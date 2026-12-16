import MathProofs.PrescribedCDC.LeafInverse
import MathProofs.PrescribedCDC.LeafSlots

/-!
# Soundness of a group of leaf-product witnesses

For a fixed leaf, the first orientation is bijective on the grid.
The second is the first followed by the stem symmetry. An output
point is present exactly when at least one preimage is present.
Threshold comparison gives all the required cap inequalities.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed
open Finset

theorem r_involution (p : Point) : map4 Rmap (map4 Rmap p) = p := funext fun i => r2 (p i)

theorem preAfter (i : Marks) (q : Point) : invFork i (forkOne (leafPoint i,q)) = q := by
  change map4 Rmap (map4 Lmap (leafPoint i) + map4 Rmap q - map4 Lmap (leafPoint i)) = _
  rw [add_sub_cancel_left,r_involution]

theorem afterPre (i : Marks) (p : Point) : forkOne (leafPoint i,invFork i p) = p := by
  change map4 Lmap (leafPoint i) + map4 Rmap (map4 Rmap (p - map4 Lmap (leafPoint i))) = p
  rw [r_involution,add_comm,sub_add_cancel]

theorem mem_join_leaf (b : Row) (i : Marks) (p : Point) :
    p ∈ ((Row.leaf i).join b).points ↔
    invFork i p ∈ b.points ∨ invFork i (twist p) ∈ b.points := by
  constructor
  · intro h
    rcases mem_union.mp h with a|a
    · obtain ⟨⟨r,q⟩,hc,rfl⟩ := mem_image.mp a
      obtain ⟨hr,hq⟩ := mem_product.mp hc
      have er : r = leafPoint i := mem_singleton.mp hr
      left
      rw [er,preAfter]
      exact hq
    · obtain ⟨⟨r,q⟩,hc,rfl⟩ := mem_image.mp a
      obtain ⟨hr,hq⟩ := mem_product.mp hc
      have er : r = leafPoint i := mem_singleton.mp hr
      right
      change invFork i (twist (twist (forkOne (r,q)))) ∈ b.points
      rw [er,twice,preAfter]
      exact hq
  · rintro (h|h)
    · exact mem_union_left _ (mem_image.mpr ⟨(leafPoint i,invFork i p),
        mem_product.mpr ⟨mem_singleton_self _,h⟩,afterPre i p⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(leafPoint i,invFork i (twist p)),
        mem_product.mpr ⟨mem_singleton_self _,h⟩,?_⟩)
      exact (congrArg twist (afterPre i (twist p))).trans (twice p)

theorem image_eq {a b : Row} {g : Group} {j x : ℕ} (h : g.refs[j]? = some x)
    (hj : j < 256) (ha : Field a (src x)) (hb : Field b (dst x))
    (ok : Positive g (pack src g.refs) (pack dst g.refs)) :
    ((Row.leaf g.i).join a).points = (b.act g.e).points := by
  ext p
  have eq := congrArg (fun w : ℕ => w.testBit (352*j)) (ok.point p)
  have contact : p ∈ ((Row.leaf g.i).join a).points ↔ rename g.e.symm p ∈ b.points := by
    rw [mem_join_leaf,← col_point h hj ha,← col_point h hj ha,← col_point h hj hb,
      ← Bool.or_eq_true_iff,← Nat.testBit_or]
    exact iff_of_eq (congrArg (· = true) eq)
  rw [contact]
  constructor
  · exact fun hq => mem_image.mpr ⟨_,hq,rename_inv g.e.symm _⟩
  · intro hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    rwa [rename_inv]

def reaches (v k : ℕ) : Bool :=
  if k = 0 then true else v.testBit 2 ||
    (if k = 1 then v.testBit 0 || v.testBit 1 else if k = 2 then v.testBit 1
     else if k = 3 then v.testBit 0 && v.testBit 1 else false)

theorem reach_exact : ∀ (v : Fin 8) (k : Fin 5), reaches v.val k.val = true ↔ k.val ≤ v.val :=
  by decide +kernel

theorem lower_bit {xs : List ℕ} {j x : ℕ} {a : Row} {f : ℕ → ℕ}
    (h : xs[j]? = some x) (hj : j < 256) (ha : Field a (f x))
    (s : Mask) (k : ℕ) (hk : k < 5) :
    (lower (pack f xs) xs.length s k).testBit (352*j) = true ↔ k ≤ a.cap s := by
  have jl := (List.getElem?_eq_some_iff.mp h).choose
  have dig (t : ℕ) (ht : t < 3) :
      (column (pack f xs) (256+3*mask s+t)).testBit (352*j) = (a.cap s).testBit t := by
    have := mask_bound s
    rw [column_at _ _ _ hj,pack_at _ h ha.present (by omega),ha.digit _ _ ht]
  have zero : (column (pack f xs) (256+3*mask s)).testBit (352*j) = (a.cap s).testBit 0 :=
    dig 0 (by decide)
  have eq : (lower (pack f xs) xs.length s k).testBit (352*j) = reaches (a.cap s) k := by
    unfold lower reaches
    dsimp only
    split_ifs <;> simp only [stripe_bit jl,Nat.testBit_or,Nat.testBit_and,dig 2 (by decide),
      dig 1 (by decide),zero,Nat.zero_testBit]
  rw [eq]
  exact reach_exact ⟨a.cap s,ha.cost s⟩ ⟨k,hk⟩

theorem caps_le {a b : Row} {g : Group} {j x : ℕ} (h : g.refs[j]? = some x)
    (hj : j < 256) (ha : Field a (src x)) (hb : Field b (dst x))
    (ok : Dominates g (pack src g.refs) (pack dst g.refs)) (s : Mask) :
    ((Row.leaf g.i).join a).cap s ≤ (b.act g.e).cap s := by
  change min 4 (min ((Row.leaf g.i).cap s + a.cap s)
    (1 + ((Row.leaf g.i).cap (opp s) + a.cap (opp s)))) ≤ b.cap (s ∘ g.e)
  by_contra! bad
  let k : Fin 4 := ⟨b.cap (s ∘ g.e),by omega⟩
  have hk : k.val = b.cap (s ∘ g.e) := rfl
  have eq := congrArg (fun w : ℕ => w.testBit (352*j)) (ok s k)
  have h1 := (lower_bit h hj ha s (k.val+1 - (Row.leaf g.i).cap s) (by omega)).mpr (by omega)
  have h2 := (lower_bit h hj ha (opp s) (k.val - (Row.leaf g.i).cap (opp s))
    (by omega)).mpr (by omega)
  have got := (lower_bit h hj hb (s ∘ g.e) (k.val+1) (by omega)).mp (by
    simpa only [Nat.testBit_or,Nat.testBit_and,h1,h2,Bool.true_and,Bool.true_or] using eq.symm)
  omega

theorem group_correct {g : Group} (ok : Verified g) {x : ℕ} (h : x ∈ g.refs)
    {a : Row} (ha : Field a (src x)) : Represents rows ((Row.leaf g.i).join a) := by
  obtain ⟨len,acts,p,c⟩ := ok
  obtain ⟨b,hb,field⟩ := exists_field (acts x h).2
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose len
  exact ⟨b,List.mem_cons_of_mem _ hb,g.e,image_eq hj lt ha field p,caps_le hj lt ha field c⟩

end MarkedTreeCut.FivePalette.Register.Packed
