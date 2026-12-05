# Exact retirement by staged erasure in a frozen-envelope model

The [proof](proof.md) gives lower bounds for history-dependent monotone erasure, characterizes static erasure footprints by cover-free families, and gives a staged finite construction. For 512 labels and up to 31 retirements, the strict exact fixed-footprint baseline needs 512 independently erasable KEM slots; the staged scheme needs 372. The saving is in native key slots, not ciphertexts or latency: that example takes 186 wraps and 31 decapsulations per envelope. A separate reduction handles a first receiver snapshot and an adaptively chosen never-opened retired registered envelope under the explicit KEM, authentication and erasure assumptions.

This is a research model, not a new cipher, a replacement for ML-KEM, an IND-CCA claim, or a real-world erasure guarantee. The [standard comparison](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf) uses ML-KEM-768 key/ciphertext sizes for accounting, not a claimed speed or standards compliance result.

Run `sh replay.sh` with Node to authenticate and repeat the availability, monotone state, snapshot and size controls. It does not execute native cryptography.
