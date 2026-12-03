module

/-! K4D9B.AxL.Bad — a deliberately non-standard axiom, imported ONLY by K4D9B.AxL.SelfTest to test `#audit_axioms`; never imported by
any proof module (native, Neon review pending). -/
@[expose] public section
namespace K4D9B.AxL.Bad
axiom bad : 1 = 2
theorem usesBad : 1 = 2 := bad
theorem good : 2 + 2 = 4 := rfl
end K4D9B.AxL.Bad
end
