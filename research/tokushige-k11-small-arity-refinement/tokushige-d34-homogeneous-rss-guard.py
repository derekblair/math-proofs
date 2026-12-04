import subprocess,sys,time,resource,os
data=sys.stdin.buffer.read()
p=subprocess.Popen([os.environ.get("LEAN", "lean"),"-j","1","-M","3000","--stdin"],stdin=subprocess.PIPE)
p.stdin.write(data);p.stdin.close()
t=time.monotonic()
while p.poll() is None:
 try:
  info=open("/proc/%d/status"%p.pid).read()
 except FileNotFoundError:
  continue
 peak=next((int(line.split()[1]) for line in info.splitlines() if line.startswith("VmHWM:")),0)
 if peak>2800000 or time.monotonic()-t>45:
  p.kill();p.wait();print("Guard stop",peak,time.monotonic()-t,flush=True);sys.exit(124)
 time.sleep(.02)
print("Lean exit %s, %.2fs, %d KiB"%(p.returncode,time.monotonic()-t,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),flush=True)
sys.exit(p.returncode)
