#!/usr/bin/env python3
"""Refine the positive-set orbit key to fix all extra sites of size 14–16."""
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text()
old='int ex1,ex2,ex3,ex4,ex5,peak'
assert old in s
s=s.replace(old,'int ex1,ex2,ex3,ex4,ex5,ex6,ex7,ex8,peak')
for i in (6,7,8):
 old=f'int ex{i}=atoi(argv[{2*i+2}]),s{i}=atoi(argv[{2*i+3}]);'
 assert old in s
 s=s.replace(old,f'ex{i}=atoi(argv[{2*i+2}]);int s{i}=atoi(argv[{2*i+3}]);')
old='''  array<unsigned char,1024> freq{};
  for(int j=0;j<7;j++){
   int c=((ex1>>j)&1)+2*((ex2>>j)&1)+4*((peak>>j)&1)+8*((ex3>>j)&1)+16*((ex4>>j)&1)+32*((ex5>>j)&1);
   int v=0;for(int i=0;i<count;i++)v|=((q[i]>>j)&1)<<i;
   ++freq[c*16+v];
  }
  string key(freq.begin(),freq.end());'''
assert old in s
s=s.replace(old,'''  // The permutation must fix EVERY signed extra site and the chosen peak.
  // Sorted coordinate patterns encode the complete multiset, not a hash.
  array<uint16_t,7> pattern{};
  for(int j=0;j<7;j++){
   int c=((ex1>>j)&1)+2*((ex2>>j)&1)+4*((peak>>j)&1)+8*((ex3>>j)&1)+16*((ex4>>j)&1)+32*((ex5>>j)&1)
        +64*((ex6>>j)&1)+128*((ex7>>j)&1)+256*((ex8>>j)&1);
   int v=0;for(int i=0;i<count;i++)v|=((q[i]>>j)&1)<<i;
   pattern[j]=uint16_t(c*16+v);
  }
  sort(pattern.begin(),pattern.end());
  string key(reinterpret_cast<const char*>(pattern.data()),sizeof(pattern));''')
Path(sys.argv[2]).write_text(s)
