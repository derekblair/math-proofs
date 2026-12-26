#!/usr/bin/env python3
"""Rank-six three-circuit E23: selected doubled three-space and six occupied sites."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int planeRepresentative=-1, e9Partition=-1;', 'int planeRepresentative=-1, e9Partition=-1, e23TripleDir=-1;')
one('  vector<pair<U,int>> occupancyCuts;',r'''
  U tripleSpace=0,tripleFixed=0;
  vector<U> tripleCores;
  if(e23TripleDir>=0){
   assert(!p&&X.size()==5&&(requiredDoublePairs==vector<int>{6,126}));
   const int z=e23TripleDir;
   assert(z>0&&z<128&&z==min({z,z^6,z^126,z^120}));
   const array<int,8> D={0,6,126,120,z,z^6,z^126,z^120};
   for(int u:D)tripleSpace|=U(1)<<u;
   for(int x:X)tripleFixed|=U(1)<<x;
   U allowed=tripleFixed;
   for(int x:P)allowed|=U(1)<<x;
   for(int x=0;x<128;x++){
    int root=128;U q=0;
    for(int d:D){root=min(root,x^d);q|=U(1)<<(x^d);}
    if(root!=x)continue;
    q&=allowed;
    if(pc(q)<6)continue;
    for(U t=q;t;t=(t-1)&q)if(pc(t)==6){
     const U f=t|tripleFixed;
     const int n=pc(f),r=affineRankProjected(f);
     if(n<=9&&r<=6&&r+9-n>=5)tripleCores.push_back(t);
    }
   }
   if(tripleCores.empty()){++circuitPrune;return false;}
  }
  vector<pair<U,int>> occupancyCuts;''')
one('   int bound=localMinimum-a;',r'''
   if(e23TripleDir>=0&&!(tripleSpace>>d&1))localMinimum=max(localMinimum,12);
   int bound=localMinimum-a;''')
one('  auto rec=[&](auto&& self,U in,U avail)->bool{',r'''
  auto tripleOK=[&](U in,U avail){
   U required=tripleFixed,allowed=tripleFixed;
   for(size_t i=0;i<P.size();i++){
    if(in>>i&1)required|=U(1)<<P[i];
    if((in|avail)>>i&1)allowed|=U(1)<<P[i];
   }
   if(pc(allowed)<9||affineRankProjected(allowed)<5)return false;
   for(U core:tripleCores)if(!(core&~allowed)){
    const U t=required|core;
    const int n=pc(t),r=affineRankProjected(t);
    if(n<=9&&r<=6&&r+9-n>=5)return true;
   }
   return false;
  };
  auto rec=[&](auto&& self,U in,U avail)->bool{''')
one('    if(need<0||need>left||corr>freeCorr)return false;',r'''
    if(need<0||need>left||corr>freeCorr)return false;
    if(e23TripleDir>=0&&(!need||need==left||!in||left<=19||left%5==0)&&
       !tripleOK(need==left?in|avail:in,(!need||need==left)?0:avail)){
      ++circuitPrune;return false;
    }
''')
one(' e9Partition=env("R9_E9_TWO_CIRCUIT_PARTITION",-1);',r'''
 e9Partition=env("R9_E9_TWO_CIRCUIT_PARTITION",-1);
 e23TripleDir=env("R9_E23_THREE_CIRCUIT_DIR",-1);
 assert(e23TripleDir==-1||(e23TripleDir>0&&e23TripleDir<128&&!originalRankSeven&&e9Partition<0));
''')
one(' if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);',r'''
 if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);
 if(e23TripleDir>=0)assert(TOTAL==9&&SIZ==12&&cap==0&&k==5&&
    ex1==23&&ex2==94&&ex3==111&&ex4==113&&s1==-1&&s2==-1&&atoi(argv[9])==1&&atoi(argv[11])==-1);
''')
one(' if(originalRankSeven||e9Partition>=0)assert(projectTwoPairs);',' if(originalRankSeven||e9Partition>=0||e23TripleDir>=0)assert(projectTwoPairs);')
one('cap==0&&(k>=7||originalRankSeven||e9Partition>=0)','cap==0&&(k>=7||originalRankSeven||e9Partition>=0||e23TripleDir>=0)')
one(' if(needOriginalCircuit||e9Partition>=0)printf("circuit-prune=%lld partition=%d\\n",circuitPrune,e9Partition);',' if(needOriginalCircuit||e9Partition>=0||e23TripleDir>=0)printf("circuit-prune=%lld partition=%d triple-dir=%d\\n",circuitPrune,e9Partition,e23TripleDir);')
print(s,end='')
