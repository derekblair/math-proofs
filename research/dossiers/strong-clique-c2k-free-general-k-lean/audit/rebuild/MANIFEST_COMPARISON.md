# Reconciliation of the review's .olean manifest digest

The previously unexplained aggregate difference is reproduced entirely by manifest serialization: filename collation and the optional `./` prefix. Both fresh bakkie runs produce the review's recorded SHA-256 **7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d** when filenames relative to the `olean` directory are sorted using `LC_ALL=en_US.UTF-8`, without a `./` prefix, before passing them to `sha256sum`.

This is derived from the actual 33 newly rebuilt `.olean` files, not copied from the review. The resulting alternate manifest is `audit/rebuild/OLEAN_HASHES_review_format.sha256`; the independently generated run-specific versions are `audit/rebuild/run1/OLEAN_HASHES_review_format.sha256` and `audit/rebuild/run2/OLEAN_HASHES_review_format.sha256`.

## Exact reproduction

From the forward-fix worktree (the runtime replay directories are created by the commands in BUILD_REPORT.md):

```sh
(
  cd .pr220-fix/replay-run1/olean || exit
  find . -type f -name '*.olean' -printf '%P\0' |
    LC_ALL=en_US.UTF-8 sort -z |
    xargs -0 sha256sum
) > .pr220-fix/OLEAN_HASHES_review_format.sha256
sha256sum .pr220-fix/OLEAN_HASHES_review_format.sha256
```

The checksum is `7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d`. Replacing `replay-run1` with `replay-run2` yields identical manifest bytes and the same checksum. The pipeline's checksum was also executed directly and independently of the Python comparison script.

The sorting key is the **entire relative filename**, before hashes are calculated; it is not the digest or the completed checksum line. Each output line uses the standard GNU `sha256sum` text format: 64 lowercase hexadecimal digits, two spaces, the relative filename, then LF; the file ends in LF.

The installed `locale -a` readback on bakkie was:

```text
C
C.utf8
POSIX
en_US.utf8
```

`LC_ALL=en_US.UTF-8 locale charmap` returned `UTF-8`. The environment's default `LC_ALL` was `C.UTF-8`, explaining why the initial bytewise-sort recipe did not reproduce the review's aggregate.

## Measured manifest checksums

Both runs give each checksum below:

| Filename collation | Filename prefix | Manifest SHA-256 |
|---|---|---|
| C | none | `26385ab7926ad5628196696b56c2b4ca957d4ef599e33e868df95fd0a7ada664` |
| C | `./` | `31de7aca40915c2f33fe0ec404e247677942f48a8a3056003c080a23f6af6fb5` |
| en_US.UTF-8 | none | `7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d` |
| en_US.UTF-8 | `./` | `72ced912d267dd47e453f112665b9dae149894c78e94c9ad9ef3bf033835a594` |

For these particular 33 filenames, the two collations differ only at positions 31 and 32: C places `KGen/TutteBerge.olean` before `KGen/TutteBergeEasy.olean`; en_US.UTF-8 reverses them. The file bytes and individual checksums are unchanged.

The comparison covered all eight run/format combinations and checked both no-prefix en_US.UTF-8 aggregates against the review's recorded checksum. Its machine-readable results are in `audit/rebuild/manifest-comparison.json` (dossier-relative). The shell pipeline above independently reproduces the matching format.

## Scope of the comparison

- Both run directories contain exactly 33 `.olean` files, and direct byte comparison confirmed 33/33 identical between the two fresh runs.
- All 39 recorded hashes for the Lean modules, audit sources, replay/setup scripts and pin files in `REVIEW-MP220.md` match the current branch bytes.
- The original review supplies an aggregate checksum but does not include the original per-object manifest or its generation command. Therefore the reviewer's exact command/locale is not asserted as known. The independently derived serialization above reproduces its aggregate exactly, providing checksum agreement with the recorded review evidence.
- Retaining the explicit C-collated `./` manifest as the primary reproducibility record is sound; the alternate manifest explains its different aggregate checksum. No source change or additional build was needed.
