import C8OppositePairStocks
import C8ExteriorRowStock
import C8MaximumMatchingCount

namespace C8Skeleton.ContactMask

open Ports Finset
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def pairIndex (i : Fin (2*k)) : Fin k × Bool :=
  (⟨i.val/2,by have := i.isLt; omega⟩, decide (i.val%2=1))

def pairIndexEquiv (k : Nat) : (Fin k × Bool) ≃ Fin (2*k) where
  toFun p := pairEnd p.1 p.2
  invFun := pairIndex
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b
      · change (2*i.val+0)/2 = i.val
        omega
      · change (2*i.val+1)/2 = i.val
        omega
    · cases b <;> simp [pairIndex,pairEnd,Bool.toNat] <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val%2=1 <;> simp [pairIndex,pairEnd,h,Bool.toNat] <;> omega

def pairRoom (g : Graph) (Δ : ℕ) (bank : List (Finset (Fin (2*k))))
    (i : Fin (2*k)) : Nat :=
  if bank.any (fun s => decide (i ∈ potential g s)) then Δ-rowCount g i else 0

def pairCross (g : Graph) (bank : List (Finset (Fin (2*k)))) (q : Fin k) : Nat :=
  if bank.any (fun s => decide
    (pairEnd q false ∈ potential g s ∧ pairEnd q true ∈ potential g s)) then 2 else 0

theorem graph_pair_stock_bound [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (haveType : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (opposite : ∀ (q : Fin k) x y, (∀ i, x ≠ c i) → (∀ i, y ≠ c i) →
      H.Adj (c (pairEnd q false)) x → H.Adj (c (pairEnd q true)) y → x = y)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
        (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have off (u : C8ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
    fun e => u.property ⟨i,e.symm⟩
  have allows (i : Fin (2*k)) (x : V) (offx : ∀ j, x ≠ c j) (e : H.Adj (c i) x) :
      contacts G c x ∈ bank ∧ i ∈ potential g (contacts G c x) := by
    have hi := (mem_contacts c x i).2 e
    exact ⟨haveType x offx ⟨i,hi⟩, actual_subset_potential g c x offx amb hpair sub strong hi⟩
  have stock (i : Fin (2*k)) : spokeCount H c i ≤ pairRoom g Δ bank i := by
    unfold pairRoom
    cases flag : bank.any (fun s => decide (i ∈ potential g s))
    · have z : spokeCount H c i = 0 := by
        apply spokeCount_empty c i
        intro x offx e
        obtain ⟨t,p⟩ := allows i x offx e
        have yes : bank.any (fun s => decide (i ∈ potential g s)) = true :=
          List.any_eq_true.mpr ⟨contacts G c x,t,decide_eq_true p⟩
        rw [flag] at yes
        contradiction
      simp [z]
    · simpa using (spokeCount_le_budget g c amb sub Δ cap i)
  have cross (q : Fin k) (u : C8ActualIncidence.Exterior c)
      (l : H.Adj (c (pairEnd q false)) u.val) (r : H.Adj (c (pairEnd q true)) u.val) :
      2 ≤ pairCross g bank q := by
    obtain ⟨ta,la⟩ := allows (pairEnd q false) u.val (off u) l
    obtain ⟨_,ra⟩ := allows (pairEnd q true) u.val (off u) r
    have yes : bank.any (fun s => decide (pairEnd q false ∈ potential g s ∧
      pairEnd q true ∈ potential g s)) = true :=
      List.any_eq_true.mpr ⟨contacts G c u.val,ta,decide_eq_true ⟨la,ra⟩⟩
    unfold pairCross
    rw [yes]
    simp
  let T (p : Fin k × Bool) (u : C8ActualIncidence.Exterior c) : Prop :=
    H.Adj (c (pairEnd p.1 p.2)) u.val
  letI : DecidableRel T := fun p u => inferInstanceAs (Decidable (H.Adj (c (pairEnd p.1 p.2)) u.val))
  have total := C8OppositePairStocks.pair_total T
    (fun p => pairRoom g Δ bank (pairEnd p.1 p.2)) (pairCross g bank)
    cross (fun p => stock (pairEnd p.1 p.2))
    (fun q x y l r => Subtype.ext (opposite q x.val y.val (off x) (off y) l r))
  have eq : (∑ p : Fin k × Bool, (univ.filter (T p)).card) =
      ∑ i : Fin (2*k), spokeCount H c i :=
    Equiv.sum_comp (pairIndexEquiv k) (fun i => spokeCount H c i)
  change (∑ p : Fin k × Bool, (univ.filter (T p)).card) ≤
    (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
       (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) at total
  rw [eq] at total
  have cnt := C8ActualIncidence.total_le H c cover
  change H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at cnt
  have iz := interior_le_insideCand c amb hpair strong sub
  omega

#print axioms pairIndexEquiv
#print axioms graph_pair_stock_bound
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

/-- The opposite-end and support-cover tests follow from actual maximum
matching, without assumptions about the permissible bank. -/
theorem graph_pair_stock_of_maximum {k : ℕ} {V : Type} {G H : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ k)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (haveType : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
        (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  let e (q : Fin k) (b : Bool) := c (pairEnd q b)
  have inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2) :=
    c.injective.comp (pairIndexEquiv k).injective
  have hm := C8MaxMatching.reps_matching inj hpair
  have hmax : ∀ N, C8MaxMatching.IsMatching H.Adj N →
      N.card ≤ (C8MaxMatching.reps e).card := by
    intro N h
    rw [C8MaxMatching.reps_card inj]
    exact maximum N h
  have off (x : V) (hx : ∀ i, x ≠ c i) : C8MaxMatching.Unmatched (C8MaxMatching.reps e) x :=
    (C8MaxMatching.reps_unmatched_iff e x).mpr (fun ⟨i,b,h⟩ => hx (pairEnd i b) h)
  refine graph_pair_stock_bound g c amb hpair sub strong ?_ Δ bound cap bank haveType ?_ arithmetic
  · intro x y hxy
    by_contra! h
    exact C8MaxMatching.unmatched_independent hm hmax
      (off x (fun i he => h.1 ⟨i,he.symm⟩))
      (off y (fun i he => h.2 ⟨i,he.symm⟩)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ C8MaxMatching.reps e :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact C8MaxMatching.unmatched_neighbors_eq hm hmax hi (off x hx) (off y hy) hix hiy

#print axioms graph_pair_stock_of_maximum
end C8Skeleton.ContactMask
