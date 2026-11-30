# Exact cached route and a negative timing result

The standalone pilot copies the integer definitions needed for the finite mixed route. Lean verifies `AgrawalIV1.iv1CachedMixedRoute_eq`: the cached checker returns exactly the reference result whenever supplied the checked terminal cap. On two actual curved intervals for sample-size slab 1714–1999, both the original direct check and the cached check pass in the kernel. The cached result also transports back to the original route.

In this matched Lean-profiler comparison, the reference type check took 2.20 s and the cached check 4.13 s. Thus this example does **not** establish a speedup, and this draft does not switch the terminal census to the cache on that basis. Both directed arithmetic definitions and their exact equivalence remain available for further profiling.

Run `lake env lean IV1CachedRoutePilot.lean` with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`; verified exit 0, 137624 bytes, SHA-256 `f53a774c8e50bbb0ee8f6916a3031c8d65927b49be11762da612869eaa20834b`. The three pilot statements and route equality use only the standard axioms. This is only a two-interval benchmark, not a complete Lean proof of Agrawal IV.1.
