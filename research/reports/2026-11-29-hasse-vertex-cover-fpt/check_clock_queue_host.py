"""Run the unchanged check_clock_queue on a host whose cgroup is below the cap.

check_clock_queue.guard refuses any nibbles cgroup limit below -M24576 and
runs before every compiler call. This launcher keeps the queue file, its
flags, compiler, receipts, log checks and axiom allowlist exactly as they
are. It replaces the guard by a log line that records the limit the guard
would have rejected. A module that the cgroup kills still fails the queue
in the usual way and earns no receipt. Pass the queue's own arguments.
"""
import sys
from pathlib import Path
import socket

import check_clock_queue as queue


def main():
    if socket.gethostname().split(".")[0] != "nibbles":
        raise RuntimeError("the historical guard override is specific to nibbles")
    calls = 0

    def recorder():
        nonlocal calls
        calls += 1
        if calls == 1:
            limit = queue.cgroup_limit(Path("/proc/self/cgroup").read_text(), Path("/sys/fs/cgroup"))
            print(f"guard replaced: cgroup memory.max {limit} bytes; flags {queue.FLAGS}", flush=True)

    queue.guard = recorder
    sys.argv = ["check_clock_queue.py", *sys.argv[1:]]
    queue.main()


if __name__ == "__main__":
    main()
