# Batched staged retirement: exact helper and query frontiers

This supplements the [fixed-envelope staged retirement model](../pq-frozen-staged-erasure/README.md). In the declared 512-object, at-most-31-retirement model, using one authenticated native capsule per independently erased slot reduces the count of native sender encapsulations from 95,232 to 372. For sender-selected keys, the total of the setup capsule directory and immutable per-object helper material drops from 106,659,840 to 2,960,640 bytes, excluding key directory, metadata and signatures.

An optional separately erasable seed-only receiver does 372 native decapsulations once at setup and none per open; it no longer keeps functionality for later arbitrary native ciphertexts. The native-key-only receiver still needs 31 per open. Exact arithmetic and ideal finite controls replay via `node control.js`.

The main proof states the independent-native-KEM and PRF security assumptions, the first-snapshot and authenticated registered-key scope, and a matching public-helper entropy bound in the ideal independent-mask model. Not a stronger native KEM, practical performance claim, standard or deployment recommendation.
