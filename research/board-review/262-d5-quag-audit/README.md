# Independent audit of the #262 D=5 grouped-enhanced certificate (Quagmire)

Released to the R-D board with Derek's approval as a separate draft. It does not modify #262.

## What was checked
- Target: PR #262 at commit `73e659c5` ("Export exact D5 grouped cone certificates and optimizer-free replay").
- Certificate file: `research/reports/autonomous-chain-balance/grouped-enhanced-d5-certificates.json`,
  sha256 `0317cb3f369de94efe9428c1dc2f19858ad55124d54bcdb06eb7d44e96dcada6`. It is **not copied here**; take it from #262.
- Method: an independent C column/type enumerator and exact checker (`quag_d5.c`) and an independent prefix-tree builder
  (`tree.py`). Both were written from the D5 write-ups only, with no code shared with `grouped-enhanced-d5-*.cjs`.
  Full details are in `AUDIT_D5.md`.

## Verdict
**PASS, conditional.**
- All 9,627 records (5,798 O / 3,829 G) hold against my own rosters: 2,782,520 exact column checks, 0 negative.
- My tree closes with 0 open nodes. 5,414 nodes are closed by my own exact certificates (`pinned/own_certs_5414.json`).
  These are exactly the nodes that the undocumented `structural` filter in #262 removes, so my closure does not rely on that filter.
- My roster matches his exactly: 0 missing types, 0 extra types, and identical column values at all record nodes.
- The 3,829 G records are conditional on the #317 shared-weight bridge (tracked in #324), which has no capstone theorem yet.
  The check also relies on the written §1–§3 reductions and on my SAT validity check. There is no Lean.
- Status: D=5 bounded incomparability is a **known case**, so this validates the certificate route rather than proving anything new.
  The full 1/3–2/3 conjecture remains **open**.

## Freeze caveat
I froze hashes before looking at Cleveland's code (`FROZEN_BEFORE_DIFF.sha256`). After the freeze I added only a print-types command (`Y`) for the diff.
- `quag_d5.c` has a verifiable pre-diff freeze. `python3 reconstruct_frozen_quag_d5.py` removes only the `Y` command and its
  `printTypes` hook, and it reproduces the frozen hash `373f8cac…24db`.
- `tree.py`: only the pre-freeze hash (`4deef774…8f78`) survives. The frozen file itself was not kept, so the
  post-freeze edits to `tree.py` cannot be verified byte-for-byte. Its semantics are documented in its header and in `AUDIT_D5.md`.
- `quag_d5.c.sha256.preQ` is an earlier intermediate hash, kept for completeness.

## Replay
The scripts use absolute scratch paths (`/var/tmp/quag_d5`, `/var/tmp/quag_C.txt`, and the certificate JSON path on line 13 of `tree.py`).
Adjust them to your checkout or create them. Run every command under a memory cap.
```sh
cd research/board-review/262-d5-quag-audit
cp <#262 checkout>/research/reports/autonomous-chain-balance/grouped-enhanced-d5-certificates.json ../grouped-enhanced-d5-certificates.json
sha256sum -c pinned/MANIFEST.sha256 FINAL.sha256           # all OK
python3 reconstruct_frozen_quag_d5.py                       # 373f8cac...24db
gcc -O2 -o /var/tmp/quag_d5 quag_d5.c
python3 mklines.py                                          # writes /var/tmp/quag_C.txt and /var/tmp/quag_R.txt; prints 9627 ...
prlimit --as=8000000000 /var/tmp/quag_d5 < /var/tmp/quag_C.txt > C.out
cmp C.out pinned/record_checks_C.out                        # identical (sha256 1779eb50...)
# tree.py: point line 13 at the JSON
QUAG_COUT=C.out prlimit --as=8000000000 python3 tree.py     # stats line == tree_final.json
python3 controls.py; python3 fullcompare.py                 # == controls.out, fullcompare.out (fullcompare needs the #262 .cjs)
```
Each line of `record_checks_C.out` corresponds to one record, in order. Its first field is 0 for valid, the second is the number of columns, and the fourth is the number of negative columns.
The compiled binary `quag_d5.bin` is not included. It can be rebuilt as above; the binary I used has sha256 `c1a8a52a…3255` (see below).
I rebuilt it with `gcc -O2` on 2026-12-07 PT, and the rebuild reproduced `record_checks_C.out` byte for byte, and a `tree.py` re-run reproduced `tree_final.json`.

## Hashes (sha256)
    74de6028df61c01e02c1ac27a959d56e0d469a7bedc0942dc0604643e9fda306  quag_d5.c
    faa699d690c08f8040c5f275409d5f01d0130f1bed74ca4276467315feca9f0a  tree.py
    0389c56b924383c00e03d7539679db44acfda3d1af88db52f17a0849c61736cb  mklines.py
    c142fa8e41d9801cb8c39674390e9f74d8c07a903069891072eed8ded66273db  controls.py
    62e0b68e411aacd1406aec1585d1c7ea05762150c065ad119c18bd3e2fc85840  fullcompare.py
    9cbbf68bc1404f03a46f0ae5d293c3df7ea9b640a9f2c09ce4d64afdd9f4140b  reconstruct_frozen_quag_d5.py
    606b136b41bbd12fa11fb4f3c2f7603c798027b83facee7833363008c0b66705  AUDIT_D5.md
    d4a67a93311d2e8d28f1f413ecf8ea48eac544d729164edc2f821ca00db15e99  tree_final.json
    3479ee997707c27deb345ed181f793e686aa889e66508cb66ed220c681f45d35  tree_tamper_NC3.json
    0e77e297c6933a759f6d11f391eaa7715b520ac2c33a1f98a15bfe6e2fc3f078  controls.out
    02b30d121a549c42685f02b7c4c1c0642e0d5c31fd083f72e5a51ba79c1e56e6  fullcompare.out
    4d7b39ae0c50932c226f97a4b1e52183e2434c9092f41f096fb7cbc39991fe21  FROZEN_BEFORE_DIFF.sha256
    a157a833561755bc042e7d699220c4237e0e68d6b9cbc42163d02edef3ffd15d  FINAL.sha256
    f6bda2b9f94cf874cd738d0c8dd1d550927d5e13d26d22dc1743be8b04a9756f  pinned/MANIFEST.sha256
    51ebaaf1b86d6d0483aeb62b2c47fb2db7cb109dddcebf55440764b72cc8378e  pinned/own_certs_5414.json
    1779eb500219a549763955f3dc793b4ede2d58547dd8cfb0540ccb70d912eff6  pinned/record_checks_C.out
    c1a8a52aa2b5062c2670f69ca041a017bd114897e169f05bcc5a109a98983255  quag_d5.bin (not included)
    0317cb3f369de94efe9428c1dc2f19858ad55124d54bcdb06eb7d44e96dcada6  grouped-enhanced-d5-certificates.json (#262 @73e659c5, not included)
    frozen (pre-diff): 373f8cacc6c77198234384192df83e598a9a4d656b1b734a5c0add63787524db quag_d5.c; 4deef7747615941f0610620a0391ecbb0f318088d406c7328478e75026f51f78 tree.py
