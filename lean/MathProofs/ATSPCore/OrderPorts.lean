import MathProofs.ATSPCore.Assembler

/-! Explicit port orders. Products vary the right index fastest. For
numeric labels all these lists can be constructed directly from dimensions. -/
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

noncomputable def all (I : Type) [Fintype I] : Order I :=
  ⟨Finset.univ.toList,by simp,by simp⟩

end Order

end ATSPCore.Emit
