module

public import K4D9P.Check

/-! K4D9P.Full5 — a 10-bit mask with 10 bits is full (concrete kernel check, own module for the memory cap; phase B1 link;
native, Neon review pending). -/

@[expose] public section
namespace K4D9P
open K4D9C

theorem full5 : ∀ qm < 2 ^ 10, popc 10 qm = 10 → qm = 1023 := by decide +kernel

end K4D9P
end
