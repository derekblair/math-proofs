import os, subprocess, sys, time
from pathlib import Path

limit = int(sys.argv[1])
cmd = sys.argv[2:]
p = subprocess.Popen(cmd)
peak = 0
while p.poll() is None:
    try:
        st = Path(f"/proc/{p.pid}/status").read_text()
        rss = next(int(x.split()[1]) for x in st.splitlines() if x.startswith("VmRSS:"))
        peak = max(peak, rss)
    except (OSError, StopIteration):
        pass
    if peak > limit:
        p.kill()
        p.wait()
        print(f"RSS cap exceeded: {peak} KiB > {limit} KiB", file=sys.stderr)
        sys.exit(97)
    time.sleep(0.1)
print(f"peak_sampled_KiB={peak} exit={p.returncode}")
sys.exit(p.returncode)
