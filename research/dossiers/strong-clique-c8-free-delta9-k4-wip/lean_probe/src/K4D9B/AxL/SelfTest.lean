import K4D9B.AxL.Cmd
import K4D9B.AxL.Bad

/-! K4D9B.AxL.SelfTest — `#audit_axioms` accepts standard constants and rejects a non-standard axiom (native, Neon review pending). -/

/-- info: axiom audit: 2 constants under [Nat.add_comm]: axioms ⊆ [] (standard only) -/
#guard_msgs in
#audit_axioms Nat.add_comm

/-- info: axiom audit: 1 constants under [K4D9B.AxL.Bad.good]: axioms ⊆ [] (standard only) -/
#guard_msgs in
#audit_axioms K4D9B.AxL.Bad.good

/-- error: axiom audit: K4D9B.AxL.Bad.usesBad depends on K4D9B.AxL.Bad.bad -/
#guard_msgs (error) in
#audit_axioms K4D9B.AxL.Bad.usesBad
