module

public import K4D9P.QHSplit

/-! K4D9Q.QCUtil — assembling a `List.range` check from parts (native, Neon review pending). -/

@[expose] public section
namespace K4D9Q

theorem all_range_of {P : Nat → Bool} {n : Nat} (h : ∀ S, S < n → P S = true) : (List.range n).all P = true :=
  List.all_eq_true.2 fun S hS => h S (List.mem_range.1 hS)

end K4D9Q
end
