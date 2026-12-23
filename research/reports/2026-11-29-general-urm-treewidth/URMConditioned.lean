import URMUnrank

namespace URMUnrank
open Finset

variable {E C : Type} [DecidableEq E] [DecidableEq C]

/-- Pair cells with opposite signs, except for one positive cell if the
matching is valid. A missing distinguished cell gives zero. -/
structure Pairing (cells : Finset C) (sign : C → ℤ) (root : C) (flip : C → C) : Prop where
  closed : ∀ i ∈ cells, flip i ∈ cells
  inv : ∀ i ∈ cells, flip (flip i) = i
  pair : ∀ i ∈ cells, sign i + sign (flip i) = if i = root then 2 else 0

theorem Pairing.total {cells : Finset C} {sign : C → ℤ} {root : C} {flip : C → C}
    (h : Pairing cells sign root flip) :
    ∑ i ∈ cells, sign i = if root ∈ cells then 1 else 0 := by
  have perm : ∑ i ∈ cells, sign (flip i) = ∑ i ∈ cells, sign i := by
    refine sum_bij (fun i _ => flip i) h.closed ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      rw [← h.inv i hi,← h.inv j hj,e]
    · exact fun i hi => ⟨flip i,h.closed i hi,h.inv i hi⟩
  have eq : ∑ i ∈ cells, (sign i + sign (flip i)) =
      ∑ i ∈ cells, (if i = root then (2 : ℤ) else 0) := sum_congr rfl h.pair
  rw [sum_add_distrib,perm,sum_ite_eq'] at eq
  split_ifs at * <;> omega

variable (S : Finset (Finset E)) (cells : Finset E → Finset C)
    (sign : Finset E → C → ℤ) (root : Finset E → C)
    (flip : Finset E → C → C)

def signedCount (R A : Finset E) : ℕ :=
  (∑ M ∈ fiber S R A, ∑ i ∈ cells M, sign M i).toNat

theorem signedCount_eq (h : ∀ M ∈ S, Pairing (cells M) (sign M) (root M) (flip M))
    (R A : Finset E) :
    signedCount S cells sign R A = (fiber (S.filter fun M => root M ∈ cells M) R A).card := by
  have eq : fiber (S.filter fun M => root M ∈ cells M) R A =
      (fiber S R A).filter (fun M => root M ∈ cells M) := by
    ext M
    simp only [fiber,mem_filter]
    tauto
  unfold signedCount
  have total : (∑ M ∈ fiber S R A, ∑ i ∈ cells M, sign M i) =
      ∑ M ∈ fiber S R A, if root M ∈ cells M then (1 : ℤ) else 0 :=
    sum_congr rfl (fun M hm => (h M (mem_filter.mp hm).1).total)
  rw [eq,total,← sum_filter]
  simp

theorem signedBijection (h : ∀ M ∈ S, Pairing (cells M) (sign M) (root M) (flip M))
    (es : List E) (R A : Finset E) (ha : A ⊆ R ∪ es.toFinset) :
    Set.BijOn (unrank (signedCount S cells sign) es R A)
      ↑(range (signedCount S cells sign R A))
      ↑(fiber (S.filter fun M => root M ∈ cells M) R A) :=
  bijection (signedCount_eq S cells sign root flip h) es R A ha

end URMUnrank
#print axioms URMUnrank.Pairing.total
#print axioms URMUnrank.signedCount_eq
#print axioms URMUnrank.signedBijection
