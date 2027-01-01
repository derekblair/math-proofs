"""Reconstruct the historical inputs of check_live_dispatch.py at restart 81 or later.

The six .predicted files contain the initial and later sample groups, the
first move and copy, and product probes 196 and 197. Check all published
group digests before writing anything. No native reads or coverage credit.
Use check_probe_checkpoint.py separately for the ordered complement.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

import check_probe_history as history
import check_product_probe as product
from check_div_gaps import record
from check_probe_resume import BASES, LATER


def sample_bytes(end, hashes, native):
    """Keep the original sample numbering in the initial log and probe IDs thereafter."""
    replies = history.samples(end, hashes, native)
    groups = history.sample_groups(end)

    def encode(group):
        chunk = bytearray()
        for p in group:
            tag = p if p % 4 else p//4
            for j, (a, b, phase, fields) in enumerate(replies[p]):
                line = record((tag, j, a, b), (b-a, phase, 793, *fields))
                chunk.extend((line+"\n").encode("ascii"))
        assert sha256(chunk).hexdigest() in hashes, group
        return bytes(chunk)

    # The later logs have individual published hashes, including one
    # shared by the first three jobs. Verify these before concatenating.
    first = next(groups)
    assert first == list(range(0, 196, 4))
    later = list(groups)
    assert [p for group in later for p in group] == LATER[:end]
    return encode(first), b"".join(map(encode, later))


def reconstruct(end):
    if not __debug__:
        raise RuntimeError("enable assertions")
    if end not in BASES or end < history.PRODUCT_RESTART:
        raise ValueError("need a published restart after both product scans")
    text = history.VERIFY.read_text()
    hashes = history.published(text)
    native, _ = history.receipt_tables(text, end)
    initial, later = sample_bytes(end, hashes, native)
    move, copy, scans = history.point_logs(end)
    history.copy_table(text, copy)
    history.product_tables(text, end)
    assert tuple(scans) == product.PROBES
    data = {"initial": initial, "later": later, "point": b"".join(move), "copy": b"".join(copy)}
    assert sha256(data["point"]).hexdigest() in hashes
    for p in scans:
        raw = "".join(product.expected(p)).encode("ascii")
        assert sha256(raw).hexdigest() == product.PUBLISHED[p][1]
        data[f"product{p}"] = raw
    return data


def save(directory, end):
    data = reconstruct(end)
    directory.mkdir(mode=0o700)
    for name, raw in data.items():
        path = directory / (name+".predicted")
        with path.open("xb") as out:
            out.write(raw)
        print(sha256(raw).hexdigest(), path.name)
    print("Reconstructed inputs through restart", end, "only. No native reads.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new private output directory")
    parser.add_argument("--checkpoint", type=int, required=True)
    args = parser.parse_args()
    save(args.directory, args.checkpoint)
