# Protected storage tradeoff for fixed-support retirement

For the same clean-window, frozen-support retirement model as the [baseline packet](../pq-clean-refresh-retirement/), sealed public prefix rows allow the live wrapping material to stay in forward-only coordinate chains. In the 512-object fixture this requires 384 bytes of protected seed material at the smallest checkpoint setting, rather than 11,904 bytes for independent slot keys. The original routing requires an 859,072-byte sealed public table; an optional independently checked routing uses 813,440 bytes. One native KEM setup is retained.

These are resource estimates, not end-to-end measurements. Counters, authenticated monotone anchors, signatures, ordinary lifecycle state and scratch memory are not included in the seed count. Pausing, rollback or retaining erased states can change the security model. Publication of a table does not ensure availability or defeat rollback. This is a conditional, written reduction, not a new primitive, a production implementation, a comparison proving strength over RSA/ECC or ML-KEM, or a formal security audit.

Run `sh replay.sh` for the exact synthetic routes, allowed retirement transitions and prior-disclosure freshness predicates. The script does not test quantum security or cryptographic performance.
