# Dimension 34: exceptional row law coverage in Lean

Lean proves `Tokushige34.BankGen.full_exceptional_bank_covers`: for any three ternary center words of lengths 2, 4 and 4 in the exceptional physical row, the law obtained from the corresponding balanced phase pools agrees, in every natural-valued weighted expectation, with a law in the supplied 238-law bank.

The certificate checks all 270 center-word/phase cases for the individual slot pools and all 1,350 addresses in the reduced three-slot roster. The symbolic proof connects exact integer codes to multiplication for convolution and shows that equality of such codes, with coefficient bounds, implies equality of weighted expectations. The exceptional row has mass 1,728.

Run `sh REPLAY.sh` with Lean 4.34.1. The archived successful run took 21.21 seconds and the principal theorem used only `propext` and `Quot.sound`.

This proves coverage for the exceptional row only. The ordinary length-12 row, composition of these laws with the numeric tail lemmas, the joint-hue/grid argument, and the full earlier atlas are not certified by this file.
