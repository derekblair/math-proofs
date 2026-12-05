import Lean

/-!
K4D9B.AxL.Cmd — `#audit_axioms N₁ N₂ …` (core `Lean.collectAxioms`): for every constant whose name starts with one of the given
prefixes, fail unless its axioms are among propext, Classical.choice, Quot.sound; logs the count. Native, Neon review pending.
Only imported constants are scanned (stage 1 of the constant map); self-test in K4D9B.AxL.SelfTest. Used by the full axiom audits K4D9B.AxL.* (Neon L2 review, MINOR L2-m4: `K4D9B.Ax` only sampled leaves).
-/

open Lean Elab Command

elab "#audit_axioms " ns:ident* : command => do
  let env ← getEnv
  let pres := ns.map (·.getId)
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut seen : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if pres.any (·.isPrefixOf c) then
      let axs ← collectAxioms c
      for a in axs do
        unless std.contains a do throwError m!"axiom audit: {c} depends on {a}"
        seen := seen.insert a
      n := n + 1
  logInfo m!"axiom audit: {n} constants under {pres}: axioms ⊆ {seen.toList} (standard only)"

