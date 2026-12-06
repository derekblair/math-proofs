# Literal five-mark cut signature permutation

This packet checks the actual `TerminalMain.pack` and `TerminalMain.permSig` implementations. A disjoint 5-bit lane assertion needs the premise that every source byte is at most 31: otherwise upper bits can overwrite an adjacent lane. `pack_get_small_kernel` proves the masked extraction precisely using symbolic natural-number bit extensionality, without a native-decision or compiler axiom.

The exact imperative signature loop is a fold of set operations on a 16-entry array. Every mathematical label permutation has an exactly enumerated injective mask route; normalization on the fifth label flags precisely when the packed two-sided cut code needs to be swapped. A symbolic proof combines the fold invariants, exact 120-permutation route and code validity (each getter is below 18) into the specified transport. Unused labels, complement-normalized masks and aliasing of array write positions are accounted for.

The getter projection of the real optimized `mkMove` is independent of the 65,535 iterations that populate its color tables. The ordinary proof exposes the literal monadic state action (whose generated carrier is `MProd`) and projects it without evaluating that loop. The composition `actual_relative_cut` names an actual index in the production 120-element array and proves that its raw `permSig (mkMove ...).pm` moves a cut-envelope witness to the relabelled tree.

This alone does not identify the optimized color/flux movement, prove coverage of the finite recurrence dictionary, or settle a previously open graph conjecture.
