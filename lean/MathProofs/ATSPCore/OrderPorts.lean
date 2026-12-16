import MathProofs.ATSPCore.Boolean

/-! Explicit port orders. Products vary the right index fastest. For
numeric labels all these lists can be constructed directly from
dimensions. The class `Enum` supplies the order used by the circuit
constructions, so a program is a function of the orders of its index
types. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

structure Order (I : Type) [Fintype I] where
  items : List I
  full : ∀ i, i ∈ items
  count : items.length = Fintype.card I

namespace Order
variable [Fintype I] [Fintype O]

def indices (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n,by simp,by simp⟩

def pairs (a : Order I) (c : Order O) : Order (I × O) :=
  ⟨a.items ×ˢ c.items,fun ⟨i,j⟩ => List.mem_product.mpr ⟨a.full i,c.full j⟩,
    by simp [List.length_product,a.count,c.count,Fintype.card_prod]⟩

def sum (a : Order I) (c : Order O) : Order (I ⊕ O) :=
  ⟨a.items.map Sum.inl ++ c.items.map Sum.inr,by
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,a.full i,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,c.full j,rfl⟩),
    by simp [a.count,c.count,Fintype.card_sum]⟩

def option (a : Order I) : Order (Option I) :=
  ⟨none::a.items.map some,by
    rintro (_|i)
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,a.full i,rfl⟩),
    by simp [a.count,Fintype.card_option]⟩

def bools : Order Bool := ⟨[false,true],by decide,rfl⟩

def unit : Order Unit := ⟨[()],fun _ => List.mem_singleton.mpr rfl,rfl⟩

noncomputable def all (I : Type) [Fintype I] : Order I :=
  ⟨Finset.univ.toList,by simp,by simp⟩

/-- A list of every element with exactly as many entries as the type has no repeats. -/
lemma nodup [DecidableEq I] (a : Order I) : a.items.Nodup := by
  have e : a.items.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (a.full i)
  have d : a.items.dedup.length = a.items.length := by
    rw [← List.card_toFinset,e,Finset.card_univ,a.count]
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length d)

end Order

/-- The order in which circuit constructions visit an index type. -/
class Enum (I : Type) [Fintype I] where
  order : Order I

namespace Enum
variable [Fintype I] [Fintype O]

instance (n : ℕ) : Enum (Fin n) := ⟨Order.indices n⟩
instance [Enum I] [Enum O] : Enum (I × O) := ⟨Order.pairs order order⟩
instance [Enum I] [Enum O] : Enum (I ⊕ O) := ⟨Order.sum order order⟩
instance [Enum I] : Enum (Option I) := ⟨Order.option order⟩
instance : Enum Bool := ⟨Order.bools⟩
instance : Enum Unit := ⟨Order.unit⟩

/-- The visiting order of `I` as a list. -/
abbrev items (I : Type) [Fintype I] [Enum I] : List I := (order (I := I)).items

lemma full [Enum I] (i : I) : i ∈ items I := order.full i

lemma count [Enum I] : (items I).length = Fintype.card I := order.count

lemma nodup [DecidableEq I] [Enum I] : (items I).Nodup := order.nodup

lemma toFinset [DecidableEq I] [Enum I] : (items I).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (full i)

/-- Summing along the enumeration sums over the whole type. -/
lemma sum_items [DecidableEq I] [Enum I] {M : Type} [AddCommMonoid M] (g : I → M) :
    ((items I).map g).sum = ∑ i, g i := by
  rw [← List.sum_toFinset g nodup,toFinset]

end Enum

end ATSPCore.Emit
