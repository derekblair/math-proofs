#!/usr/bin/env python3
"""Check exact possible outside-coset doubled shapes for a six-point circuit."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="struct SparseCut{U side;int floor,coset;};"
assert s.count(a)==1
s=s.replace(a,"struct SparseCut{U side;int floor,coset,direction;};")
a="  if(ambientMinimum||directionalMinimum)for(int d=1;d<128;d++){"
assert s.count(a)==1
s=s.replace(a,r'''
  vector<int> inside;
  array<int,128> withinIndex{};
  bitset<65536> cosetSubsets;
  bool shape=false;
  if(sparse){
   for(int w=0;w<128;w++)if(!reduceCoset(w)){
    withinIndex[w]=int(inside.size());
    inside.push_back(w);
   }
   shape=inside.size()==16;
   if(shape){
    vector<int> known;
    for(int x:X)known.push_back(x^X.front());
    auto save=[&](int a,int b,int c,int extra){
     array<int,128> count{};
     for(int x:known){
      ++count[a^x];++count[b^x];if(c>=0)++count[c^x];
     }
     if(extra>=0){++count[a^extra];++count[b^extra];}
     unsigned mask=0;
     for(int q:inside)if(count[q]>=2)mask|=1u<<withinIndex[q];
     for(unsigned q=mask;;q=(q-1)&mask){
      cosetSubsets.set(q);
      if(!q)break;
     }
    };
    for(int a:inside)for(int b:inside)if(a<b){
     for(int c:inside)if(b<c)save(a,b,c,-1);
     for(int x:inside)if(find(known.begin(),known.end(),x)==known.end())save(a,b,-1,x);
    }
   }
  }
'''+a)
a="sparseCuts.push_back({b,12-a,c});"
assert s.count(a)==1
s=s.replace(a,"sparseCuts.push_back({b,12-a,c,d});")
a="   int total=0,n=0;\n   for(const auto &q:sparseCuts)if(!can(q.side,q.floor)){"
assert s.count(a)==1
s=s.replace(a,r'''
   int total=0,n=0,xorDirections=0;
   unsigned oneCosetShape=0;
   for(const auto &q:sparseCuts)if(!can(q.side,q.floor)){
    xorDirections^=q.direction;
    if(shape)oneCosetShape|=1u<<withinIndex[q.direction^q.coset];
''')
a="   if(n==3&&(active[0]^active[1]^active[2])!=0)return false;"
assert s.count(a)==1
s=s.replace(a,r'''
   if(n==3&&xorDirections!=0)return false;
   if(n==1&&shape&&!cosetSubsets.test(oneCosetShape))return false;
''')
sys.stdout.write(s)
