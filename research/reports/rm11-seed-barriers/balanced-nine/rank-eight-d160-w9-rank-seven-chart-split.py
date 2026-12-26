#!/usr/bin/env python3
"""Split the common original rank-seven chart by projected rank."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def sub(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
sub('int planeRepresentative=-1;','''int planeRepresentative=-1;
int projectedRankMode=0;
''')
sub('  vector<pair<U,int>> occupancyCuts;',r'''
  array<int,3> preservingDirections{};
  U preservingPlane=0;
  if(projectedRankMode==7){
   assert(X.size()==4&&(X[0]^X[1]^X[2]^X[3])==0);
   for(int i=0;i<3;i++)preservingDirections[i]=X[0]^X[i+1];
   for(int x:X)preservingPlane|=U(1)<<x;
  }
  vector<pair<U,int>> occupancyCuts;''')
sub('   int bound=localMinimum-a;',r'''
   if(projectedRankMode==7&&find(preservingDirections.begin(),preservingDirections.end(),d)==preservingDirections.end())
      localMinimum=max(localMinimum,12);
   int bound=localMinimum-a;''')
sub('   necessaryPlanes=circuitPlaneMasks(allowed,originalRankSeven?requiredDoublePairs:vector<int>{});',r'''
   necessaryPlanes=projectedRankMode==7?vector<U>{preservingPlane}:
         circuitPlaneMasks(allowed,originalRankSeven?requiredDoublePairs:vector<int>{});''')
sub('   if(originalRankSeven&&affineRankProjected(allowed)<6){++circuitPrune;return false;}',r'''
   if(originalRankSeven&&affineRankProjected(allowed)<(projectedRankMode==7?7:6)){
     ++circuitPrune;return false;
   }''')
sub('   if(originalRankSeven&&affineRankProjected(allowed)<6)return false;',r'''
   const int minRank=originalRankSeven?(projectedRankMode==7?7:6):0;
   if(originalRankSeven&&affineRankProjected(allowed)<minRank)return false;
   if(projectedRankMode==6&&affineRankProjected(required)>6)return false;''')
sub('      (!originalRankSeven||affineRankProjected(mask|required)+9-pc(mask|required)>=6))return true;',r'''
      (!originalRankSeven||affineRankProjected(mask|required)+9-pc(mask|required)>=minRank)&&
      (projectedRankMode!=6||affineRankProjected(mask|required)<=6))return true;''')
sub(' planeRepresentative=env("R9_ORIGINAL_PLANE_REP",-1);',r'''
 planeRepresentative=env("R9_ORIGINAL_PLANE_REP",-1);
 projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);
 assert(!projectedRankMode||((projectedRankMode==6||projectedRankMode==7)&&originalRankSeven));
''')
sub(' if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);',r'''
 if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);
 if(projectedRankMode){
  assert(TOTAL==9&&SIZ==12&&k==4&&cap==0&&!spectralSites.size());
  assert(ex1==57&&ex2==86&&ex3==115&&ex4==124&&s1==1&&s2==1&&atoi(argv[9])==-1&&atoi(argv[11])==-1);
 }
''')
print(s,end='')
