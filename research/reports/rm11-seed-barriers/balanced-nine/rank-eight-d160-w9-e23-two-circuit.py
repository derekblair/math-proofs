#!/usr/bin/env python3
"""Rank-six two-circuit E23: scan both projected planes with possible shared direction."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int planeRepresentative=-1, e9Partition=-1, e23TripleDir=-1;',
    'int planeRepresentative=-1, e9Partition=-1, e23TripleDir=-1;\nbool e23Two=false;')
one('  U tripleSpace=0,tripleFixed=0;',r'''
  if(e23Two){
   assert(!p&&X.size()==5&&(requiredDoublePairs==vector<int>{6,126}));
   for(int x:X)twoFixed|=U(1)<<x;
   U eligible=twoFixed;
   for(int x:P)eligible|=U(1)<<x;
   struct MarkedPlane { U mask; int flags; };
   vector<MarkedPlane> planes;
   for(U Q:circuitPlaneMasks(eligible,{})){
    const int o=tz(Q);int flag=0;
    if(Q>> (o^6)&1)flag|=1;
    if(Q>> (o^126)&1)flag|=2;
    planes.push_back({Q,flag});
   }
   for(size_t i=0;i<planes.size();i++){
    const auto x=planes[i];
    for(size_t j=0;j<i;j++){
     const auto y=planes[j];
     if((x.flags|y.flags)!=3||pc(x.mask&y.mask)>1)continue;
     const U seed=twoFixed|x.mask|y.mask;
     const int n=pc(seed),r=affineRankProjected(seed);
     if(n<=9&&r<=6&&r+9-n>=5)twoCircuitUnions.push_back(x.mask|y.mask);
    }
   }
   if(twoCircuitUnions.empty()){++circuitPrune;return false;}
   sort(twoCircuitUnions.begin(),twoCircuitUnions.end());
   twoCircuitUnions.erase(unique(twoCircuitUnions.begin(),twoCircuitUnions.end()),twoCircuitUnions.end());
  }
  U tripleSpace=0,tripleFixed=0;''')
one('    if(e9Partition>=0&&(!need||need==left||!in||left<=19||left%5==0)&&',
    '    if((e9Partition>=0||e23Two)&&(!need||need==left||!in||left<=19||left%5==0)&&')
one(' e23TripleDir=env("R9_E23_THREE_CIRCUIT_DIR",-1);',r'''
 e23TripleDir=env("R9_E23_THREE_CIRCUIT_DIR",-1);
 e23Two=env("R9_E23_TWO_CIRCUIT",0);
 if(e23Two)assert(e23TripleDir<0&&e9Partition<0&&!originalRankSeven);''')
one(' if(e23TripleDir>=0)assert(TOTAL==9&&SIZ==12&&cap==0&&k==5&&',
    ' if(e23TripleDir>=0||e23Two)assert(TOTAL==9&&SIZ==12&&cap==0&&k==5&&')
one(' if(originalRankSeven||e9Partition>=0||e23TripleDir>=0)assert(projectTwoPairs);',
    ' if(originalRankSeven||e9Partition>=0||e23TripleDir>=0||e23Two)assert(projectTwoPairs);')
one('cap==0&&(k>=7||originalRankSeven||e9Partition>=0||e23TripleDir>=0)',
    'cap==0&&(k>=7||originalRankSeven||e9Partition>=0||e23TripleDir>=0||e23Two)')
one(' if(needOriginalCircuit||e9Partition>=0||e23TripleDir>=0)printf("circuit-prune=%lld partition=%d triple-dir=%d\\n",circuitPrune,e9Partition,e23TripleDir);',
    ' if(needOriginalCircuit||e9Partition>=0||e23TripleDir>=0||e23Two)printf("circuit-prune=%lld partition=%d triple-dir=%d two-e23=%d\\n",circuitPrune,e9Partition,e23TripleDir,e23Two);')
print(s,end='')
