import MathProofs.C6Sharp.Contacts
import MathProofs.C6Sharp.Matching

/-! Remaining degree at each matched pair bounds the number of selected exterior edges. -/

open Finset

namespace C6OrientedCount
open Finset
theorem edge_count_budget {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ Bnd : ℕ) (p q : Fin k → V) (sub : H ≤ G)
    (cap : ∀ i, G.degree (p i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i, x = p i) ∨ (∃ i, x = q i) ∨ (∃ i, y = p i) ∨ (∃ i, y = q i))
    (budget : (∑ i : Fin k, ((H.neighborFinset (q i)).filter
      fun x => ¬ ∃ j, x = p j ∨ x = q j).card) ≤ Bnd) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + Bnd := by
  classical
  let N (i : Fin k) := G.neighborFinset (p i)
  let A : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma N).image fun e => s(p e.1,e.2)
  let B : Finset (Sym2 V) := ((⊤ : SimpleGraph (Fin k)).edgeFinset).image (Sym2.map q)
  let O (i : Fin k) :=
    (H.neighborFinset (q i)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
  let C : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma O).image fun e => s(q e.1,e.2)
  have aSize : A.card ≤ k * Δ := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp
  have bSize : B.card ≤ k.choose 2 := by
    apply Finset.card_image_le.trans
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have cSize : C.card ≤ Bnd := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    exact budget
  have primary (i : Fin k) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ A :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _, (G.mem_neighborFinset _ _).mpr (sub h)⟩, rfl⟩
  have internal (i j : Fin k) (h : H.Adj (q i) (q j)) : s(q i,q j) ∈ B := by
    have ne : i ≠ j := fun he => h.ne (congrArg q he)
    exact mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
      ((⊤ : SimpleGraph (Fin k)).mem_edgeSet.mpr ne), rfl⟩
  have external (i : Fin k) (y : V) (out : ¬ ∃ j, y = p j ∨ y = q j)
      (h : H.Adj (q i) y) : s(q i,y) ∈ C :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, out⟩⟩, rfl⟩
  have classifySecondary (i : Fin k) (y : V) (h : H.Adj (q i) y) :
      s(q i,y) ∈ (A ∪ B) ∪ C := by
    by_cases out : ∃ j, y = p j ∨ y = q j
    · obtain ⟨j, rfl | rfl⟩ := out
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary j _ h.symm))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (internal i j h))))
    · exact mem_union.mpr (Or.inr (external i y out h))
  have subset : H.edgeFinset ⊆ (A ∪ B) ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i y h))))
      · exact classifySecondary i y h
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i x h.symm))))
      · rw [Sym2.eq_swap]
        exact classifySecondary i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le (A ∪ B) C
  have hv := Finset.card_union_le A B
  omega

/-- If every endpoint has at most one neighbor outside the matching support,
count all support-support edges and all exterior edges. -/
theorem support_sparse_count {V I : Type*} [Fintype V] [Fintype I]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : I → V)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = p i) ∨ (∃ i, y = p i))
    (sparse : ∀ i x y, (¬ ∃ j, x = p j) → (¬ ∃ j, y = p j) →
      H.Adj (p i) x → H.Adj (p i) y → x = y) :
    H.edgeFinset.card ≤ (Fintype.card I).choose 2 + Fintype.card I := by
  classical
  let B : Finset (Sym2 V) := (⊤ : SimpleGraph I).edgeFinset.image (Sym2.map p)
  let O (i : I) := (H.neighborFinset (p i)).filter fun x => ¬ ∃ j, x = p j
  let C : Finset (Sym2 V) := ((univ : Finset I).sigma O).image fun e => s(p e.1,e.2)
  have bSize : B.card ≤ (Fintype.card I).choose 2 :=
    Finset.card_image_le.trans_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  have oSize (i : I) : (O i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    exact sparse i x y ox oy ((H.mem_neighborFinset _ _).mp hx)
      ((H.mem_neighborFinset _ _).mp hy)
  have cSize : C.card ≤ Fintype.card I := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : I, (1 : ℕ) := Finset.sum_le_sum fun i _ => oSize i
      _ = _ := by simp
  have classify (i : I) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ B ∪ C := by
    by_cases b : ∃ j, y = p j
    · obtain ⟨j,rfl⟩ := b
      have ne : i ≠ j := fun he => h.ne (congrArg p he)
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
        ((⊤ : SimpleGraph I).mem_edgeSet.mpr ne), rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨⟨i,y⟩,mem_sigma.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, b⟩⟩,rfl⟩))
  have subset : H.edgeFinset ⊆ B ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact classify i y h
      · rw [Sym2.eq_swap]
        exact classify i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le B C
  omega

/-- Degree-six sharpening, routed by whether any endpoint has no exterior
neighbor. If every endpoint has an exterior neighbor, opposite-end
uniqueness makes each endpoint exterior-sparse. -/
theorem degree_six_from_opposite {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ 6) (small : k ≤ 3)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i b, x = e i b) ∨ (∃ i b, y = e i b))
    (opposite : ∀ i x y,
      (¬ ∃ j b, x = e j b) → (¬ ∃ j b, y = e j b) →
      H.Adj (e i false) x → H.Adj (e i true) y → x = y) :
    H.edgeFinset.card ≤ 23 := by
  classical
  let Out (x : V) := ¬ ∃ j b, x = e j b
  let Has (i : Fin k) (b : Bool) : Prop := ∃ y, Out y ∧ H.Adj (e i b) y
  by_cases all : ∀ i b, Has i b
  · let e' (a : Fin k × Bool) := e a.1 a.2
    have hb := support_sparse_count H e' (by
      intro x y h
      rcases cover h with ⟨i,b,he⟩ | ⟨i,b,he⟩
      · exact Or.inl ⟨(i,b),he⟩
      · exact Or.inr ⟨(i,b),he⟩) (by
      intro a x y hx hy hax hay
      have ox : Out x := fun ⟨i,b,h⟩ => hx ⟨(i,b),h⟩
      have oy : Out y := fun ⟨i,b,h⟩ => hy ⟨(i,b),h⟩
      obtain ⟨i,b⟩ := a
      cases b
      · obtain ⟨z,oz,haz⟩ := all i true
        exact (opposite i x z ox oz hax haz).trans (opposite i y z oy oz hay haz).symm
      · obtain ⟨z,oz,haz⟩ := all i false
        exact (opposite i z x oz ox haz hax).symm.trans (opposite i z y oz oy haz hay))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hb
    have arith (n : ℕ) (hn : n ≤ 3) : (n * 2).choose 2 + n * 2 ≤ 23 := by
      interval_cases n <;> decide
    exact hb.trans (arith k small)
  · push Not at all
    obtain ⟨i,b,hb⟩ := all
    let p (j : Fin k) := if Has j true then e j true else e j false
    let q (j : Fin k) := if Has j true then e j false else e j true
    have same (j : Fin k) (t : Bool) : e j t = p j ∨ e j t = q j := by
      by_cases h : Has j true <;> cases t <;> simp [p,q,h]
    have outside (x : V) (hx : ¬ ∃ j, x = p j ∨ x = q j) : Out x := by
      rintro ⟨j,b,rfl⟩
      exact hx ⟨j,same j b⟩
    let O (j : Fin k) := (H.neighborFinset (q j)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
    have sparse (j : Fin k) : (O j).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ax,ox⟩ := mem_filter.mp hx
      obtain ⟨ay,oy⟩ := mem_filter.mp hy
      have hax := (H.mem_neighborFinset _ _).mp ax
      have hay := (H.mem_neighborFinset _ _).mp ay
      by_cases h : Has j true
      · obtain ⟨z,hz,haz⟩ := show Has j true from h
        have hxz := opposite j x z (outside x ox) hz (by simpa [q,h] using hax) haz
        have hyz := opposite j y z (outside y oy) hz (by simpa [q,h] using hay) haz
        exact hxz.trans hyz.symm
      · have hx' : H.Adj (e j true) x := by simpa [q,h] using hax
        exact (h ⟨x, outside x ox, hx'⟩).elim
    have empty : O i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ha,ho⟩ := mem_filter.mp hx
      have hadj := (H.mem_neighborFinset _ _).mp ha
      by_cases h : Has i true
      · cases b
        · exact hb ⟨x, outside x ho, by simpa [q,h] using hadj⟩
        · exact hb h
      · exact h ⟨x, outside x ho, by simpa [q,h] using hadj⟩
    have sumCap : (∑ j : Fin k, (O j).card) ≤ k - 1 := by
      rw [← Finset.sum_erase_add _ _ (mem_univ i)]
      simp only [empty,card_empty,add_zero]
      calc
        _ ≤ ∑ j ∈ (univ : Finset (Fin k)).erase i, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ => sparse j
        _ = _ := by simp
    have hh := edge_count_budget G H k 6 (k-1) p q sub (fun j => cap (p j))
      (by
        intro x y h
        rcases cover h with ⟨j,b,rfl⟩ | ⟨j,b,rfl⟩ <;> rcases same j b with he | he
        · exact Or.inl ⟨j,he⟩
        · exact Or.inr (Or.inl ⟨j,he⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j,he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j,he⟩))) sumCap
    have arith (n : ℕ) (hn : n ≤ 3) : n * 6 + n.choose 2 + (n - 1) ≤ 23 := by
      interval_cases n <;> decide
    exact hh.trans (arith k small)

end C6OrientedCount

namespace C6MaxMatching
open Finset

theorem degree_six_of_maximum {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ 6)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k)
    (small : k ≤ 3) : H.edgeFinset.card ≤ 23 := by
  classical
  have hm := reps_matching inj edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card inj]
    exact maximum N h
  apply C6OrientedCount.degree_six_from_opposite G H k e sub cap small
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hmax ((reps_unmatched_iff e x).mpr (fun ⟨i,b,hh⟩ => h.1 i b hh))
      ((reps_unmatched_iff e y).mpr (fun ⟨i,b,hh⟩ => h.2 i b hh)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact unmatched_neighbors_eq hm hmax hi
      ((reps_unmatched_iff e x).mpr hx) ((reps_unmatched_iff e y).mpr hy) hix hiy

theorem degree_six_small_matching_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (cap : ∀ x, G.degree x ≤ 6)
    (matchCap : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3) :
    H.edgeFinset.card ≤ 23 := by
  obtain ⟨k,e,hi,he,hm⟩ := exists_maximum_indexed H
  have hk : k ≤ 3 := by
    have h := matchCap (reps e) (reps_matching hi he)
    simpa only [reps_card hi] using h
  exact degree_six_of_maximum G H k e sub cap hi he hm hk

end C6MaxMatching

namespace C6Skeleton.ContactMask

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
    · cases b <;> simp [pairIndex,pairEnd,Bool.toNat]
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
  let : Fintype (C6ActualIncidence.Exterior c) := Fintype.ofFinite _
  have off (u : C6ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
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
  have cross (q : Fin k) (u : C6ActualIncidence.Exterior c)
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
  let T (p : Fin k × Bool) (u : C6ActualIncidence.Exterior c) : Prop :=
    H.Adj (c (pairEnd p.1 p.2)) u.val
  let : DecidableRel T := fun p u => inferInstanceAs (Decidable (H.Adj (c (pairEnd p.1 p.2)) u.val))
  have total := C6OppositePairStocks.pair_total T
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
  have cnt := C6ActualIncidence.total_le H c cover
  change H.edgeFinset.card ≤ (C6ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at cnt
  have iz := interior_le_insideCand c amb hpair strong sub
  omega

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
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
    (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ k)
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
  have hm := C6MaxMatching.reps_matching inj hpair
  have hmax : ∀ N, C6MaxMatching.IsMatching H.Adj N →
      N.card ≤ (C6MaxMatching.reps e).card := by
    intro N h
    rw [C6MaxMatching.reps_card inj]
    exact maximum N h
  have off (x : V) (hx : ∀ i, x ≠ c i) : C6MaxMatching.Unmatched (C6MaxMatching.reps e) x :=
    (C6MaxMatching.reps_unmatched_iff e x).mpr (fun ⟨i,b,h⟩ => hx (pairEnd i b) h)
  refine graph_pair_stock_bound g c amb hpair sub strong ?_ Δ bound cap bank haveType ?_ arithmetic
  · intro x y hxy
    by_contra! h
    exact C6MaxMatching.unmatched_independent hm hmax
      (off x (fun i he => h.1 ⟨i,he.symm⟩))
      (off y (fun i he => h.2 ⟨i,he.symm⟩)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ C6MaxMatching.reps e :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact C6MaxMatching.unmatched_neighbors_eq hm hmax hi (off x hx) (off y hy) hix hiy

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

def pairedMaskBank {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) : List (Finset (Fin (2*k))) :=
  ((List.finRange (2*k)).sublists.map List.toFinset).filter fun s =>
    decide (maskPossible g Δ paths s ∧ (potential g s).Nonempty)

theorem pairedMaskBank_complete {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) (s : Finset (Fin (2*k)))
    (p : maskPossible g Δ paths s) (n : (potential g s).Nonempty) :
    s ∈ pairedMaskBank g Δ paths := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨maskList s, ?_, ?_⟩, decide_eq_true ⟨p,n⟩⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · ext i
    exact List.mem_toFinset.trans (mem_maskList s i)

theorem graph_admitted_pair_stocks {k : ℕ} {V : Type} {G H : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (len : g.length = 2*k) (zero : OutsideZero (k := k) g)
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ k)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q false))
        (max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q true))
          (pairCross g (pairedMaskBank g Δ paths) q))) ≤ bound) :
    H.edgeFinset.card ≤ bound :=
  graph_pair_stock_of_maximum g c amb hpair sub strong maximum Δ bound cap
    (pairedMaskBank g Δ paths)
    (fun x off used => actual_mask_in_bank g c x off len amb zero hpair sub strong
      free Δ cap paths sound _ (pairedMaskBank_complete g Δ paths) used)
    arithmetic

end C6Skeleton.ContactMask
