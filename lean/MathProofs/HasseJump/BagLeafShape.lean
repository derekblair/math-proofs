import MathProofs.HasseJump.BagLeafWords

/-! # Filling a shape with proposed loads

Use a distinct padding symbol for the absent child of a unary group.
A terminal has exactly one load. Each other group receives a nonempty
typical word in the available capacity. Shortening arbitrary bounded
words gives an offer with exactly the same set of feasible root bags.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Profile

deriving instance DecidableEq for Target

inductive Shape (n : ℕ) where
  | pad
  | tip (mask : Area n)
  | fork (mask : Area n) (left right : Shape n)
  deriving DecidableEq

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {s t : Target n} {q : Shape n}

/-- Arbitrary load words when short is false, typical words otherwise. -/
inductive Labels (k : ℕ) (short : Bool) : Shape n → Target n → Prop where
  | pad : Labels k short .pad (.tip ∅ 0)
  | tip {C : Area n} {i} : C.card + i ≤ k+1 → Labels k short (.tip C) (.tip C i)
  | fork {C : Area n} {l r s t w} : C.card ≤ k+1 → w ≠ [] → (short = true → Typical w) →
      (∀ x ∈ w, x ≤ k+1-C.card) → Labels k short l s → Labels k short r t →
      Labels k short (.fork C l r) (segment C s t w)

def proposals (k : ℕ) : Shape n → Finset (Target n)
  | .pad => {.tip ∅ 0}
  | .tip C => if C.card ≤ k+1 then (range (k+1-C.card+1)).image (Target.tip C) else ∅
  | .fork C l r =>
    if C.card ≤ k+1 then
      let L := proposals k l
      let R := proposals k r
      let W := words (k+1-C.card)
      L.biUnion fun s => R.biUnion fun t => W.image (segment C s t)
    else ∅

theorem mem_proposals : s ∈ proposals k q ↔ Labels k true q s := by
  constructor
  · induction q generalizing s with
    | pad =>
      intro h
      rw [show s = .tip ∅ 0 from mem_singleton.mp h]
      exact .pad
    | tip C =>
      rw [proposals]
      split
      · intro h
        obtain ⟨i,m,rfl⟩ := mem_image.mp h
        have := mem_range.mp m
        exact .tip (by omega)
      simp
    | fork C l r il ir =>
      rw [proposals]
      split
      · rename_i small
        simp only [mem_biUnion,mem_image,mem_words]
        rintro ⟨a,ma,b,mb,w,⟨ne,ok,cap⟩,rfl⟩
        exact .fork small ne (fun _ => ok) cap (il ma) (ir mb)
      simp
  intro h
  induction h with
  | pad => exact mem_singleton_self _
  | tip cap =>
    rw [proposals,ite_eq_left (by omega)]
    exact mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩
  | fork small ne ok cap _ _ il ir =>
    rw [proposals,ite_eq_left small]
    exact mem_biUnion.mpr ⟨_,il,mem_biUnion.mpr ⟨_,ir,mem_image.mpr
      ⟨_,mem_words.mpr ⟨ne,ok rfl,cap⟩,rfl⟩⟩⟩

theorem Labels.shorten (h : Labels k false q s) :
    ∃ t ∈ proposals k q, Raises s t ∧ Raises t s := by
  induction h with
  | pad => exact ⟨_,mem_proposals.mpr .pad,.refl _,.refl _⟩
  | tip cap => exact ⟨_,mem_proposals.mpr (.tip cap),.refl _,.refl _⟩
  | @fork C l r s t w small ne _ cap _ _ il ir =>
    obtain ⟨a,ma,la,ra⟩ := il
    obtain ⟨b,mb,lb,rb⟩ := ir
    obtain ⟨⟨up,down⟩,typ⟩ := reduce_spec w
    have ne' := mt (below_empty down).mp ne
    exact ⟨segment C a b (reduce w),mem_proposals.mpr
      (.fork small ne' (fun _ => typ) (down.cap cap) (mem_proposals.mp ma) (mem_proposals.mp mb)),
      segment_le la lb up ne,segment_le ra rb down ne'⟩

def accepted (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (q : Shape n) :=
  (proposals k q).filter fun s => passes G U A k s = true

theorem mem_accepted (sym : ∀ x y, G x y = G y x) :
    s ∈ accepted G U A k q ↔ Labels k true q s ∧
      ∃ b g, Raises (actual A b) s ∧ Grafts A k b g ∧
        g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g := by
  rw [accepted,mem_filter,mem_proposals,passes,decide_eq_true_eq,← nonempty_iff_ne_empty]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨B,m⟩
    obtain ⟨b,g,le,d,l,all,c,w,_⟩ := (roots_compare sym).mp m
    exact ⟨b,g,le,d,l,all,c,w⟩
  rintro ⟨b,g,le,d,l,all,c,w⟩
  exact ⟨g.bag,(roots_compare sym).mpr ⟨b,g,le,d,l,all,c,w,rfl⟩⟩

theorem Labels.recover (sym : ∀ x y, G x y = G y x) (h : Labels k false q s)
    (m : B ∈ roots G U A k s) :
    ∃ t ∈ accepted G U A k q, Raises t s ∧ roots G U A k t = roots G U A k s := by
  obtain ⟨t,p,up,down⟩ := h.shorten
  have eq := Subset.antisymm (down.roots (U := U) (A := A) (k := k) sym) (up.roots sym)
  refine ⟨t,mem_filter.mpr ⟨p,?_⟩,down,eq⟩
  rw [passes,decide_eq_true_eq,eq]
  exact nonempty_iff_ne_empty.mp ⟨_,m⟩

end HasseJump.Frontier.Detour.Leaf
