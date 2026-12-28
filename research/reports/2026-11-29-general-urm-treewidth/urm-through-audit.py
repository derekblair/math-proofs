"""Feed the direct descriptions into the named rank and unrank sessions.

Use the existing six-channel, arithmetic and enumeration checks. Each fixture
constructs its streams once, then the sessions replay the same immutable bits.
No reference table or expected description enters the producer.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


direct, shuttle = map(load, ("direct", "shuttle"))
index = shuttle.index
delivery = index.delivery


def replay():
    source = delivery.allocation.translate
    link = delivery.handoff.assemble
    named = index.named
    pending = []
    stats, sessions, writer, waits = Counter(), Counter(), Counter(), Counter()
    prefix, scans = Counter(), [Counter(), Counter()]

    def translate(bits, v, b, depth):
        assert not pending
        src, tag, left, right = direct.slot.split(direct.tag(b-1)+bytes(bits), (1, 0), prefix)
        assert src == bits
        pending.append((tag, (left, right), depth))
        return source(src, v, b, depth)

    def produce(tree, b, v, s, m, unused):
        tag, clocks, depth = pending.pop()
        assert b == len(tag.live)
        tape, stored = direct.direct(tree, tag, clocks, v, s, m, stats, scans, writer, waits, b"")
        assert len(stored) == depth
        stats.update(trees=1, nodes=depth, script=len(tape), stored=sum(map(len, stored)))
        # The named reader needs only the released description.
        return tape, None

    def assemble(api, out, b, parsed, meter):
        result = link(api, out, b, parsed, meter)
        stats.update(linked=1, program=len(out.tape))
        return result

    def checked(edges, bags, weights, force, permit, size, totals, **kw):
        before = totals.copy()
        named(edges, bags, weights, force, permit, size, totals, **kw)
        diff = totals-before
        assert not pending and diff["inputs"] == 1
        assert diff["channels"] == 6*(diff["accepted"]+diff["rejections"])
        assert diff["charged"] == diff["trace_work"]+diff["arithmetic"]
        sessions.update(diff)

    with patch.object(delivery.allocation, "translate", translate), \
            patch.object(delivery.producer, "produce", produce), \
            patch.object(delivery.handoff, "assemble", assemble), \
            patch.object(index, "named", checked):
        shuttle.sessions()
    assert stats["trees"] == stats["linked"] == prefix["splits"] == sessions["inputs"] == 9
    assert sessions["rejections"] == 4 and sessions["rank"] == sessions["unrank"] > 0
    assert stats["passed"] == stats["popped"] and stats["raw"] == stats["hits"]+stats["misses"]
    print("Linked from direct output", stats)
    print("Compared with enumeration", {k: sessions[k] for k in (
        "accepted", "rejections", "rank", "unrank", "round_trips", "channels", "decisions",
        "probes", "solves", "negative", "restricted", "empty", "trace_ticks", "trace_work",
        "arithmetic", "charged")})


if __name__ == "__main__":
    replay()
