import Haar319DirectTree

namespace Haar319Row

def atPrefix (s : Bool × Row7) (prev index : Nat) : List Bool → (Bool × Row7) × Nat × Nat
  | [] => (s,prev,index)
  | b::bs =>
    let digit := if b then 1 else 0
    let next := nextPort prev digit
    atPrefix (directPort s next) next (2*index+digit) bs

theorem directTree_prefix (sh sl : Nat → Nat) (s : Bool × Row7) (prev index d k : Nat) :
    directTree sh sl s prev index (d+k) = true ↔
      ∀ bits : List Bool, bits.length = d →
        let n := atPrefix s prev index bits
        directTree sh sl n.1 n.2.1 n.2.2 k = true := by
  induction d generalizing s prev index with
  | zero =>
    constructor
    · intro h bits hb
      have e : bits = [] := List.length_eq_zero_iff.mp hb
      subst bits
      simpa only [Nat.zero_add, atPrefix] using h
    · intro h
      simpa only [Nat.zero_add, atPrefix] using h [] rfl
  | succ d ih =>
    rw [Nat.succ_add]
    simp only [directTree, Bool.and_eq_true]
    constructor
    · rintro ⟨h0,h1⟩ bits hb
      cases bits with
      | nil => simp at hb
      | cons b bs =>
        have he : bs.length = d := Nat.succ.inj hb
        cases b
        · simpa only [atPrefix, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
            ((ih _ _ _).mp h0) bs he
        · simpa only [atPrefix, ↓reduceIte] using ((ih _ _ _).mp h1) bs he
    · intro h
      constructor
      · apply (ih _ _ _).mpr
        intro bs hb
        simpa only [atPrefix, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
          h (false::bs) (congrArg Nat.succ hb)
      · apply (ih _ _ _).mpr
        intro bs hb
        simpa only [atPrefix, ↓reduceIte] using h (true::bs) (congrArg Nat.succ hb)

#print axioms directTree_prefix
end Haar319Row
