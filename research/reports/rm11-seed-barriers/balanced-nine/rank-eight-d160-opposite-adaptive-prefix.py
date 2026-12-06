#!/usr/bin/env python3
"""Partition opposite feasibility by the first actual unforced branch decisions."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="  auto rec=[&](auto&& self,U in,U avail)->bool{"
assert s.count(a)==1
s=s.replace(a,r'''
  const char *depthText=getenv("R7_OPP_ADAPT_DEPTH"), *bitsText=getenv("R7_OPP_ADAPT_BITS");
  const int adaptDepth=depthText?atoi(depthText):0, adaptBits=bitsText?atoi(bitsText):0;
  assert(0<=adaptDepth&&adaptDepth<=16&&0<=adaptBits&&adaptBits<(1<<adaptDepth));
  auto rec=[&](auto&& self,U in,U avail,int depth)->bool{
''')
a="    if(!need||need==left){"
assert s.count(a)==1
s=s.replace(a,a+r'''
     // Leaves above the requested depth belong only to the zero
     // extension of their actual path, giving a disjoint partition.
     if(depth<adaptDepth&&(adaptBits>>depth))return false;
''')
a="    return self(self,in,avail^b)||self(self,in|b,avail^b);"
assert s.count(a)==1
s=s.replace(a,r'''
    if(depth<adaptDepth){
     const U next=(adaptBits>>depth&1)?in|b:in;
     return self(self,next,avail^b,depth+1);
    }
    return self(self,in,avail^b,depth)||self(self,in|b,avail^b,depth);
''')
a="  return rec(rec,U(bits)<<P.size(),((U(1)<<L.size())-1)&~fixed);"
assert s.count(a)==1
s=s.replace(a,r'''
  if(adaptDepth)assert(n==0);
  return rec(rec,U(bits)<<P.size(),((U(1)<<L.size())-1)&~fixed,0);
''')
sys.stdout.write(s)
