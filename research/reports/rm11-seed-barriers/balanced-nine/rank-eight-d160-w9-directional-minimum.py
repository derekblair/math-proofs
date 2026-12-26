#!/usr/bin/env python3
"""Recover the ambient size-12 floor in locally unpairable directions."""
import sys
p=sys.stdin.read()
a="int ambientMinimum=0;"
assert p.count(a)==1
p=p.replace(a,a+"\nbool directionalMinimum=false;")
a="  vector<pair<U,int>> occupancyCuts;"
assert p.count(a)==1
p=p.replace(a,a+r'''
  U knownProjected=0;
  if(directionalMinimum){
   assert(TOTAL==9&&SIZ==12&&p==0&&int(X.size())==k);
   for(int x:X)knownProjected|=U(1)<<x;
  }
''')
a="  if(ambientMinimum)for(int d=1;d<128;d++){"
assert p.count(a)==1
p=p.replace(a,"  if(ambientMinimum||directionalMinimum)for(int d=1;d<128;d++){")
a="   int bound=ambientMinimum-a;"
assert p.count(a)==1
p=p.replace(a,r'''
   int localMinimum=ambientMinimum;
   if(directionalMinimum){
    int pairs=0;
    for(int x:X)if(x<(x^d)&&(knownProjected>>(x^d)&1))++pairs;
    // Each yet unknown position can add at most one pair in any
    // one direction. Distinct lifted pairs project distinctly.
    localMinimum=max(localMinimum,pairs+TOTAL-k<2?12:9);
   }
   int bound=localMinimum-a;
''')
a=' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);'
assert p.count(a)==1
p=p.replace(a,a+r'''
 directionalMinimum=getenv("R9_DIRECTIONAL_MINIMUM")!=nullptr;
''')
sys.stdout.write(p)
