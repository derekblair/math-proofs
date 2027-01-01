import MathProofs.HasseJump.BagLeafPort
import MathProofs.HasseJump.BagLeafShape
import MathProofs.HasseJump.BagProfileDual

/-! # Complementary targets for a whole retained tree

Generate both targets in one traversal of a shape. A genuine terminal
with empty mask can spend the full budget. An absent child is always
empty on both sides. Only the first word at each group needs shortening.
The opposite comparison transports the second word in the same step.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Profile

variable {n k : ℕ} {q : Shape n} {s t a b : Target n} {short : Bool}

inductive Dual (k : ℕ) (short : Bool) : Shape n → Target n → Target n → Prop where
  | pad : Dual k short .pad (.tip ∅ 0) (.tip ∅ 0)
  | tip {C : Area n} {i} : C.card + i ≤ k+1 →
      Dual k short (.tip C) (.tip C i) (.tip C (k+1-C.card-i))
  | fork {C : Area n} {l r s t a b w} : C.card ≤ k+1 → w ≠ [] →
      (short = true → Typical w) → (∀ x ∈ w, x ≤ k+1-C.card) →
      Dual k short l s a → Dual k short r t b →
      Dual k short (.fork C l r) (segment C s t w) (segment C a b (spare (k+1-C.card) w))

def pairs (k : ℕ) : Shape n → Finset (Target n × Target n)
  | .pad => {(.tip ∅ 0, .tip ∅ 0)}
  | .tip C =>
    if C.card ≤ k+1 then
      (range (k+1-C.card+1)).image fun i => (.tip C i, .tip C (k+1-C.card-i))
    else ∅
  | .fork C l r =>
    if C.card ≤ k+1 then
      let L := pairs k l
      let R := pairs k r
      let W := words (k+1-C.card)
      L.biUnion fun u => R.biUnion fun v => W.image fun w =>
        (segment C u.1 v.1 w, segment C u.2 v.2 (spare (k+1-C.card) w))
    else ∅

theorem mem_pairs : (s,t) ∈ pairs k q ↔ Dual k true q s t := by
  constructor
  · induction q generalizing s t with
    | pad =>
      rw [pairs,mem_singleton]
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .pad
    | tip C =>
      rw [pairs]
      split
      · intro m
        obtain ⟨i,hi,eq⟩ := mem_image.mp m
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have := mem_range.mp hi
        exact .tip (by omega)
      simp
    | fork C l r il ir =>
      rw [pairs]
      split
      · rename_i small
        simp only [mem_biUnion,mem_image,mem_words]
        rintro ⟨⟨x,u⟩,h,⟨y,v⟩,g,w,⟨ne,ok,cap⟩,eq⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .fork small ne (fun _ => ok) cap (il h) (ir g)
      simp
  intro h
  induction h with
  | pad => exact mem_singleton_self _
  | tip cap =>
    rw [pairs,ite_eq_left (by omega)]
    exact mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩
  | fork small ne ok cap _ _ il ir =>
    rw [pairs,ite_eq_left small]
    exact mem_biUnion.mpr ⟨_,il,mem_biUnion.mpr ⟨_,ir,mem_image.mpr
      ⟨_,mem_words.mpr ⟨ne,ok rfl,cap⟩,rfl⟩⟩⟩

theorem Dual.labels (h : Dual k short q s t) : Labels k short q s := by
  induction h with
  | pad => exact .pad
  | tip cap => exact .tip cap
  | fork small ne ok cap _ _ il ir => exact .fork small ne ok cap il ir

theorem segment_mate {C : Area n} {w : List ℕ} (small : C.card ≤ k+1)
    (ne : w ≠ []) (cap : ∀ x ∈ w, x ≤ k+1-C.card) (l : Mate k s a) (r : Mate k t b) :
    Mate k (segment C s t w) (segment C a b (spare (k+1-C.card) w)) := by
  induction w with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp cap
    have fits : C.card + x + (k+1-C.card-x) ≤ k+1 := by omega
    cases xs with
    | nil => exact .fork fits l r
    | cons => exact .fork fits (ih (by simp) rest) (.tip (by simp))

theorem Dual.mate (h : Dual k short q s t) : Mate k s t := by
  induction h with
  | pad => exact .tip (by simp)
  | tip cap => exact .tip (by omega)
  | fork small ne _ cap _ _ il ir => exact segment_mate small ne cap il ir

theorem Dual.shorten (h : Dual k false q s t) :
    ∃ a b, (a,b) ∈ pairs k q ∧ Raises s a ∧ Raises t b ∧ Raises a s ∧ Raises b t := by
  induction h with
  | pad => exact ⟨_,_,mem_pairs.mpr .pad,.refl _,.refl _,.refl _,.refl _⟩
  | tip cap => exact ⟨_,_,mem_pairs.mpr (.tip cap),.refl _,.refl _,.refl _,.refl _⟩
  | @fork C l r s t a b w small ne _ cap _ _ il ir =>
    obtain ⟨x,u,mx,lx,lu,rx,ru⟩ := il
    obtain ⟨y,v,my,ly,lv,ry,rv⟩ := ir
    obtain ⟨⟨up,down⟩,typ⟩ := reduce_spec w
    have nz := mt (below_empty down).mp ne
    have full : spare (k+1-C.card) w ≠ [] := by simpa [spare] using ne
    have cut : spare (k+1-C.card) (reduce w) ≠ [] := by simpa [spare] using nz
    exact ⟨segment C x y (reduce w),segment C u v (spare (k+1-C.card) (reduce w)),
      mem_pairs.mpr (.fork small nz (fun _ => typ) (down.cap cap)
        (mem_pairs.mp mx) (mem_pairs.mp my)),
      segment_le lx ly up ne,segment_le lu lv (down.spare_rev _) full,
      segment_le rx ry down nz,segment_le ru rv (up.spare_rev _) cut⟩

end HasseJump.Frontier.Detour.Leaf.Port
