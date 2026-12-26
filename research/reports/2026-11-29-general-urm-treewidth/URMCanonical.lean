import URMRowJoin
import URMTable

namespace URMForestLift.Reduction.Summary.Bits
open Finset

namespace RowOrder

/-- Keep the lexicographic orders local. Other code uses the pointwise
orders on products and functions. -/
def pair {X Y : Type} (l : LinearOrder X) (r : LinearOrder Y) : LinearOrder (X × Y) :=
  letI := l
  letI := r
  LinearOrder.lift' (fun p : X × Y => toLex p) (by
    intro x y h
    exact congrArg ofLex h)

def vector {X : Type} (n : ℕ) (o : LinearOrder X) : LinearOrder (Fin n → X) :=
  letI := o
  LinearOrder.lift' List.ofFn List.ofFn_injective

def tokens (b m : ℕ) {X : Type} [LinearOrder X] : LinearOrder (Token b m → X) :=
  let e : Token b m ≃ Fin (b+m) := finSumFinEquiv
  LinearOrder.lift' (fun f : Token b m → X => List.ofFn (f ∘ e.symm)) (by
    intro f g h
    have eq := List.ofFn_injective h
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun eq (e i))

def order (b n m : ℕ) : LinearOrder (Row b n m) :=
  let e : Vertex b n ≃ Fin (b+n) := finSumFinEquiv
  let vertex := LinearOrder.lift' e e.injective
  let bits := vector b (inferInstance : LinearOrder Bool)
  let code := tokens b m (X := Fin (Fintype.card (Token b m) + 1))
  pair bits (pair bits (pair (vector m (pair vertex vertex))
    (pair (vector m (inferInstance : LinearOrder Bool)) code)))

end RowOrder

variable {b n m k j : ℕ}

def presentations (s : Row b n m) :=
  (rows b n m).filter fun x => sameKey (decode x) (decode s) = true

theorem mem_presentations (s x : Row b n m) :
    x ∈ presentations s ↔ label (decode x) = label (decode s) := by
  simp only [presentations,rows,mem_filter,mem_univ,true_and,sameKey_iff,label]

theorem presentations_nonempty (s : Row b n m) : (presentations s).Nonempty :=
  ⟨s,(mem_presentations s s).mpr rfl⟩

/-- Even redundant orientations and unused rank slots get a fixed
representation. This exhaustive selection is intended for small bags. -/
def canonical (s : Row b n m) : Row b n m :=
  letI := RowOrder.order b n m
  (presentations s).min' (presentations_nonempty s)

theorem canonical_label (s : Row b n m) :
    label (decode (canonical s)) = label (decode s) := by
  letI := RowOrder.order b n m
  exact (mem_presentations s _).mp (min'_mem _ (presentations_nonempty s))

theorem canonical_eq (s t : Row b n m) :
    canonical s = canonical t ↔ label (decode s) = label (decode t) := by
  constructor
  · intro h
    rw [← canonical_label s,← canonical_label t,h]
  · intro h
    have eq : presentations s = presentations t := by
      ext x
      rw [mem_presentations,mem_presentations,h]
    letI := RowOrder.order b n m
    have same (p q : Finset (Row b n m)) (hp : p.Nonempty) (hq : q.Nonempty)
        (e : p = q) : p.min' hp = q.min' hq := by
      subst q
      rfl
    exact same _ _ (presentations_nonempty s) (presentations_nonempty t) eq

theorem canonical_idem (s : Row b n m) : canonical (canonical s) = canonical s :=
  (canonical_eq _ _).mpr (canonical_label s)

namespace RowJoin

/-- A query on the emitted entries, for example the projection sign
times the indicator of a destination key. Each code contributes once,
including when two different codes emit the same entry. -/
def accumulate (s : Row b n m) (t : Row b k j)
    (pay : Output.Entry (bag b n k).card → ℤ) : ℤ :=
  ∑ c : ↥(orders (canonical s) (canonical t)),
    (branch (canonical s) (canonical t) c).elim 0 pay

theorem accumulate_congr (s s' : Row b n m) (t t' : Row b k j)
    (hs : sameKey (decode s) (decode s') = true)
    (ht : sameKey (decode t) (decode t') = true)
    (pay : Output.Entry (bag b n k).card → ℤ) :
    accumulate s t pay = accumulate s' t' pay := by
  have left := (canonical_eq s s').mpr ((sameKey_iff ..).mp hs)
  have right := (canonical_eq t t').mpr ((sameKey_iff ..).mp ht)
  unfold accumulate
  rw [left,right]

end RowJoin
end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.mem_presentations
#print axioms URMForestLift.Reduction.Summary.Bits.presentations_nonempty
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_label
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_eq
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_idem
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.accumulate_congr
