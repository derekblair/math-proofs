# Reuse the parsed moment input during active-half lifts

The original lift-preparation script rereads and splits the entire
rooted bank for each nonempty representative. The normalized Walsh
data, signed transform and allowed lift pairs are already in that
representative's moment input. The chart and basis portions of the
parity header are constant across a slot; only the representative's
transform changes.

The experimental cache takes the lift menu from the moment input and
builds the static header once per slot. This replaces repeated
full-bank reads with one scan and small per-representative reads in
the lift-preparation step. For a slot with `R` nonempty representatives
and `B` rooted records, that removes `R` scans of `B` records.
It does not change the asymptotic complexity of the overall search.

On 32 controls from two seven-active banks, the full reference and
cached headers, all 52 emitted lift rows, and all terminal logs
match byte for byte. Observed lift-script time across the 32 paired
checks was 2.04 seconds versus 1.72 seconds; this does not include
the header improvement or measure the full search. The cache is
not yet used in an exclusion run.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`a457d2975a72a9161b332bdb79f63ed9c446b60e89117ab1202f32c4b984984a`.
Extract and run `bash replay.sh` using Python 3 and C++20.

- [Part 00](m25-r7-active-lift-cache-1502-part-00)

- [Part 01](m25-r7-active-lift-cache-1502-part-01)

- [Part 02](m25-r7-active-lift-cache-1502-part-02)

- [Part 03](m25-r7-active-lift-cache-1502-part-03)
