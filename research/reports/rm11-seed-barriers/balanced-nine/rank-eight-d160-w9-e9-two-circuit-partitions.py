#!/usr/bin/env python3
"""The rank-six E9 chart forces two projected 4-circuits in prescribed planes."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def replace(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
replace('int planeRepresentative=-1;',r'''
int planeRepresentative=-1, e9Partition=-1;
''')
replace('  vector<pair<U,int>> occupancyCuts;',r'''
  vector<U> twoCircuitUnions;
  vector<int> firstPlane,secondPlane;
  U twoFixed=0;
  if(e9Partition>=0){
   assert(p==0&&X.size()==size_t(k));
   assert((requiredDoublePairs==vector<int>{6,48,64,126}));
   const auto& d=requiredDoublePairs;
   const int p=e9Partition+1;
   firstPlane={d[0],d[p]};
   for(int i=1;i<4;i++)if(i!=p)secondPlane.push_back(d[i]);
   for(int x:X)twoFixed|=U(1)<<x;
   U eligible=twoFixed;
   for(int x:P)eligible|=U(1)<<x;
   for(U a:circuitPlaneMasks(eligible,firstPlane))
    for(U b:circuitPlaneMasks(eligible,secondPlane)){
      assert(pc(a&b)<=1);
      const U seed=twoFixed|a|b;
      const int n=pc(seed),r=affineRankProjected(seed);
      if(n<=9&&r<=6&&r+9-n>=5)twoCircuitUnions.push_back(a|b);
    }
   if(twoCircuitUnions.empty()){++circuitPrune;return false;}
  }
  vector<pair<U,int>> occupancyCuts;''')
replace('   int bound=localMinimum-a;',r'''
   auto inPlane=[d](const vector<int>& x){return x.size()==2&&
        (d==x[0]||d==x[1]||d==(x[0]^x[1]));};
   if(e9Partition>=0&&!inPlane(firstPlane)&&!inPlane(secondPlane))
    localMinimum=max(localMinimum,12);
   int bound=localMinimum-a;''')
replace('  auto rec=[&](auto&& self,U in,U avail)->bool{',r'''
  auto twoCircuitsOK=[&](U in,U avail){
   U required=twoFixed,allowed=twoFixed;
   for(size_t i=0;i<P.size();i++){
    if(in>>i&1)required|=U(1)<<P[i];
    if((in|avail)>>i&1)allowed|=U(1)<<P[i];
   }
   if(pc(allowed)<9||affineRankProjected(allowed)<5)return false;
   for(U pair:twoCircuitUnions)if(!(pair&~allowed)){
    const U t=required|pair;
    const int n=pc(t),r=affineRankProjected(t);
    if(n<=9&&r<=6&&r+9-n>=5)return true;
   }
   return false;
  };
  auto rec=[&](auto&& self,U in,U avail)->bool{''')
replace('    if(need<0||need>left||corr>freeCorr)return false;',r'''
    if(need<0||need>left||corr>freeCorr)return false;
    if(e9Partition>=0&&(!need||need==left||!in||left<=19||left%5==0)&&
       !twoCircuitsOK(need==left?in|avail:in,(!need||need==left)?0:avail)){
      ++circuitPrune;return false;
    }
''')
replace(' projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);',r'''
 projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);
 e9Partition=env("R9_E9_TWO_CIRCUIT_PARTITION",-1);
 assert(-1<=e9Partition&&e9Partition<3);
 if(e9Partition>=0)assert(!originalRankSeven&&!projectedRankMode&&planeRepresentative<0);
''')
replace(' if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);',r'''
 if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);
 if(e9Partition>=0)assert(TOTAL==9&&SIZ==12&&cap==0&&(k==3||k==5)&&
    ex1==9&&ex2==14&&ex3==57&&ex4==119&&s1==1&&s2==1&&atoi(argv[9])==1&&atoi(argv[11])==1);
''')
replace(' if(originalRankSeven)assert(projectTwoPairs);',' if(originalRankSeven||e9Partition>=0)assert(projectTwoPairs);')
replace('cap==0&&(k>=7||originalRankSeven)','cap==0&&(k>=7||originalRankSeven||e9Partition>=0)')
replace(' if(needOriginalCircuit)printf("circuit-prune=%lld\\n",circuitPrune);',' if(needOriginalCircuit||e9Partition>=0)printf("circuit-prune=%lld partition=%d\\n",circuitPrune,e9Partition);')
print(s,end='')
