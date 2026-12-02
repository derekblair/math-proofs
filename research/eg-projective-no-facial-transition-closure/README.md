# Projective max-eight transition closure and localized facial triples

[Complete no-facial theorem](closure/PROOF.md): arbitrary partial
triangle truncation of a polyhedral cubic projective core with
face lengths 5–8 forces an 8-, 16-, or 32-cycle when no primal
corner lies on three octagons. There are no restrictions on
nonfacial octagon triangles, contact with heptagons, or markings.

[Localized extension](LOCALIZATION.md): a facial octagon corner
is also allowed unless each of its three octagons touches a low
nonoctagonal face. Low means a pentagon with zero or one mark,
or a hexagon or heptagon with zero marks. The checker needs
no changes: restrict selected patches to low-touching octagons
and treat the other octagons as high when tracing their flanks.

[Structure and earlier replays](ears/PROOF.md) reduce every
transition cycle to a pentagonal or hexagonal ear pattern.
The full cold checks close all extended low C3/C4 collar
assignments, both C6 mark-bit shapes, and all 2,726,736
endpoint-compatible C5 masks.

Run `sha256sum -c SOURCE.sha256`, `bash ears/check.sh | diff -
ears/REPLAY.log`, and `bash closure/check.sh | diff -
closure/REPLAY.log`. Run each stage in a fresh copy.
Neither the geometry nor the full theorem is Lean-certified.
No unrestricted projective 5–8 case or full conjecture is claimed.
