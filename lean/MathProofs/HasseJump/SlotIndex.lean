import MathProofs.HasseJump.CliqueIndex
import Mathlib.Data.Fintype.BigOperators

/-! # Recovering required arcs from two bits per vertex

A feasible selection is the unique perfect matching between its occupied outgoing
and incoming slots in the bipartite graph of allowed arcs. The labels
witnessing feasibility prove that repeated elimination of forced matches
recovers the entire selection. The decoder never needs those labels.
-/

namespace HasseJump.Clique.Slots
open Finset PrefixRank
open SignedDecisions (Selection winners mem_winners)

variable {V : Type}

def questions (xs : List V) := xs ×ˢ [false,true]

theorem questions_length (xs : List V) : (questions xs).length = 2 * xs.length := by
  simp [questions,List.length_product,Nat.mul_comm]

theorem questions_mem {xs : List V} (all : ∀ x, x ∈ xs) (q : V × Bool) :
    q ∈ questions xs := by
  rcases q with ⟨x,b⟩
  cases b <;> simp [questions,List.mem_product,all]

variable [Fintype V] {E S T M : Selection V}

/-- False asks for an incoming arc, true for an outgoing arc. -/
def bit (q : V × Bool) (S : V → V → Bool) : Bool :=
  decide (∃ y, (if q.2 then S q.1 y else S y q.1) = true)

theorem bit_out {x : V} : bit (x,true) S = true ↔ ∃ y, S x y = true := by
  simp [bit]

theorem bit_in {y : V} : bit (y,false) S = true ↔ ∃ x, S x y = true := by
  simp [bit]

private def Fits (E S M : Selection V) : Prop :=
  (∀ x y, S x y = true → M x y = true) ∧
  ∀ x y, M x y = true → E x y = true ∧ (∃ v, S x v = true) ∧ (∃ u, S u y = true)

private def bad (S M : Selection V) :=
  univ.filter fun x => ∃ y, M x y = true ∧ S x y = false

variable [DecidableEq V]

/-- Whenever a row has only one remaining candidate, reserve its column. -/
def claimColumns (M : Selection V) : Selection V :=
  fun x y => M x y && decide
    (∀ u, M u y = true → (∀ v, M u v = true → v = y) → u = x)

private theorem claim_fits (ok : Feasible E S) (h : Fits E S M) : Fits E S (claimColumns M) := by
  constructor
  · intro x y xy
    rw [claimColumns,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨h.1 x y xy,?_⟩
    intro u uy unique
    obtain ⟨v,uv⟩ := (h.2 u y uy).2.1
    have e := unique v (h.1 u v uv)
    exact ok.2.2.1 y u x (e ▸ uv) xy
  · intro x y xy
    exact h.2 x y (Bool.and_eq_true_iff.mp xy).1

private theorem bad_decrease (ok : Feasible E S) (h : Fits E S M) :
    (bad S (claimColumns M)).card ≤ (bad S M).card - 1 := by
  have sub : bad S (claimColumns M) ⊆ bad S M := by
    intro x hx
    obtain ⟨_,y,xy,no⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,y,(Bool.and_eq_true_iff.mp xy).1,no⟩
  by_cases pos : 0 < (bad S M).card
  · obtain ⟨f,hf⟩ := ok.2.2.2
    obtain ⟨x,hx,top⟩ := exists_max_image (bad S M) f (card_pos.mp pos)
    have gone : x ∉ bad S (claimColumns M) := by
      intro hx'
      obtain ⟨_,y,xy,no⟩ := mem_filter.mp hx'
      rw [claimColumns,Bool.and_eq_true,decide_eq_true_eq] at xy
      obtain ⟨m,r⟩ := xy
      obtain ⟨a,_,u,uy⟩ := h.2 x y m
      have lt : f x < f u := by
        rw [(hf u y (ok.1 u y uy)).1 uy]
        exact (hf x y a).2 no
      have unique : ∀ v, M u v = true → v = y := by
        intro v uv
        cases e : S u v with
        | true => exact ok.2.1 u v y e uy
        | false => exact (lt.not_ge (top u (mem_filter.mpr ⟨mem_univ _,v,uv,e⟩))).elim
      have eq := r u (h.1 u y uy) unique
      exact lt.ne (congrArg f eq.symm)
    have less : (bad S (claimColumns M)).card < (bad S M).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => gone (e.symm ▸ hx)⟩)
    omega
  · have := card_le_card sub
    omega

def prune : ℕ → Selection V → Selection V
  | 0, M => M
  | n+1, M => prune n (claimColumns M)

private theorem prune_eq (ok : Feasible E S) {n : ℕ} (h : Fits E S M)
    (lim : (bad S M).card ≤ n) : prune n M = S := by
  induction n generalizing M with
  | zero =>
    rw [prune]
    funext x y
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun m => ?_,h.1 x y⟩
    by_contra no
    have p : 0 < (bad S M).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,y,m,Bool.eq_false_iff.mpr no⟩⟩
    omega
  | succ n ih =>
    rw [prune]
    have := bad_decrease ok h
    exact ih (claim_fits ok h) (by omega)

def decode (E : Selection V) (b : V × Bool → Bool) : Selection V :=
  prune (Fintype.card V) fun x y => E x y && (b (x,true) && b (y,false))

theorem decode_eq (ok : Feasible E S) : decode E (fun q => bit q S) = S := by
  unfold decode
  refine prune_eq ok ?_ (card_le_univ _)
  constructor
  · intro x y xy
    simp only [Bool.and_eq_true,bit_out,bit_in]
    exact ⟨ok.1 x y xy,⟨y,xy⟩,⟨x,xy⟩⟩
  · intro x y xy
    simpa only [Bool.and_eq_true,bit_out,bit_in] using xy

theorem eq_of_bits (hs : Feasible E S) (ht : Feasible E T)
    (agree : ∀ q, bit q S = bit q T) : S = T :=
  (decode_eq hs).symm.trans ((congrArg (decode E) (funext agree)).trans (decode_eq ht))

/-- The same digit budget works for every subfamily, independently of
the score range or the form of the conditioning. -/
theorem family_bound (s : Finset (Selection V)) (ok : ∀ S ∈ s, Feasible E S) :
    s.card ≤ 2^(2 * Fintype.card V) := by
  let code : ↥s → (V × Bool → Bool) := fun T q => bit q T.val
  have inj : Function.Injective code := fun S T e =>
    Subtype.ext (eq_of_bits (ok S.val S.property) (ok T.val T.property) (fun q => congrFun e q))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Nat.mul_comm] using Fintype.card_le_of_injective code inj

theorem questions_separate {xs : List V} (all : ∀ x, x ∈ xs) (s : Finset (Selection V))
    (ok : ∀ S ∈ s, Feasible E S) : Separates ((questions xs).map bit) s := by
  intro A ha B hb same
  exact eq_of_bits (ok A ha) (ok B hb) fun q =>
    same _ (List.mem_map_of_mem (questions_mem all q))

def recover (E : Selection V) (xs : List V) (bs : List Bool) : Selection V :=
  decode E fun q => bs.getD ((questions xs).idxOf q) false

theorem recover_eq {xs : List V} (all : ∀ x, x ∈ xs) (ok : Feasible E S) :
    recover E xs ((questions xs).map fun q => bit q S) = S := by
  unfold recover
  refine Eq.trans (congrArg (decode E) ?_) (decode_eq ok)
  funext q
  have h := List.idxOf_lt_length_iff.mpr (questions_mem all q)
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    List.getElem_idxOf h,Option.map_some,Option.getD_some]

variable (w : V × V → ℤ) (lt : V → V → Prop) [DecidableRel lt]

noncomputable def count (p : Decisions (V × Bool)) :=
  annotationCount w lt (p.map fun q => (bit q.1,q.2))

theorem count_eq (p : Decisions (V × Bool)) :
    count w lt p = (fiber bit (winners w lt) p).card := by
  rw [count,annotationCount_eq]
  apply congrArg Finset.card
  ext S
  rw [mem_fiber,mem_fiber]
  apply and_congr_right
  intro _
  constructor
  · intro h q hq
    exact h (bit q.1,q.2) (List.mem_map_of_mem hq)
  · intro h q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact h r hr

theorem inverse [IsStrictOrder V lt] (xs : List V) (all : ∀ x, x ∈ xs) :
    let c := count w lt
    let qs := questions xs
    (∀ T ∈ winners w lt, PrefixRank.rank bit c T qs [] < c [] ∧
      unrank c qs [] (PrefixRank.rank bit c T qs []) = qs.map (fun q => bit q T)) ∧
    ∀ i, i < c [] → ∃ T ∈ winners w lt, PrefixRank.rank bit c T qs [] = i ∧
      unrank c qs [] i = qs.map (fun q => bit q T) := by
  exact PrefixRank.inverse bit (winners w lt) (count w lt) (count_eq w lt) (questions xs)
    (questions_separate (E := coversB lt) all _ fun T h => ((mem_winners w lt T).mp h).1)

end HasseJump.Clique.Slots
