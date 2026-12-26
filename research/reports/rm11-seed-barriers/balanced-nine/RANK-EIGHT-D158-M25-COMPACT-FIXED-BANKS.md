# Compact exact storage for fixed-side signed banks

The larger fixed banks are the next bottleneck in the count-17
search. The same suffix feasibility table can enumerate them without
storing a 64-integer Walsh spectrum per attained row. With at most
one zero-centered correction on the fixed side, an attained row
is determined by its occupied point mask and the optional negative
zero point. The signs at ordinary points are fixed by the chart.
The Walsh transform is invertible, so comparing these compact records
does not collapse distinct rows.

The new generator stores compact keys during the enumeration and
removes their images under the full verified chart stabilizer. It
checks that every orbit image belongs to the original roster. Only
orbit representatives are converted back to Walsh spectra for the
phase join.

The original and compact generators agree on the attained row counts
2,100, 166,992, and 274,120 for three four- and six-active controls.
An independent transpose-action checker expands their representatives
and compares the exact canonical orbit keys, rather than just the
counts. All 5, 65, and 130 orbit keys respectively agree. This is
a bank representation improvement, not a new exclusion.

Base64-decode [the source and replay archive](m25-r7-k17-compact-bank-part-00).
Gzip SHA-256: `d684debebf2a9a64ba7ead83f68067744b4d6557061d582197327b930f09706c`.
Run `bash replay.sh` after extraction. The live comparisons passed.
