#!/usr/bin/env python3
"""Exact independent-cut completion via the product of small cube components."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="bool completeDoubles(const vector<int>& X) {"
assert s.count(a)==1
s=s.replace(a,r'''
int independentCubeCompletion(const vector<int>& X){
 const int r=int(requiredDoublePairs.size());
 if(r>4)return -1;
 if(!r)return 1;
 const int cell=1<<r;
 array<int,16> cube{};
 array<bool,128> used{};
 for(int i=0;i<cell;i++){
  int v=0;for(int j=0;j<r;j++)if(i>>j&1)v^=requiredDoublePairs[j];
  if(used[v])return -1; // dependent directions: use the earlier exact search
  used[v]=true; cube[i]=v;
 }
 // Cache local component tables by known-site coordinates. For independent
 // directions the coordinate shape depends only on r, not on the directions.
 static array<vector<array<unsigned char,81>>,5> tab;
 static array<vector<bool>,5> ready;
 if(tab[r].empty()){tab[r].resize(1u<<cell);ready[r].resize(1u<<cell);}
 int states=1;for(int i=0;i<r;i++)states*=3;
 array<unsigned,4> lows{};
 for(int j=0;j<r;j++)for(int i=0;i<cell;i++)if(!(i>>j&1))lows[j]|=1u<<i;
 const unsigned full=(1u<<cell)-1;
 auto local=[&](unsigned known)->const array<unsigned char,81>&{
  auto& best=tab[r][known];
  if(ready[r][known])return best;
  ready[r][known]=true;best.fill(99);
  unsigned avail=full^known;
  for(unsigned u=avail;;u=(u-1)&avail){
   const unsigned set=u|known;
   const int sz=popcount(set);
   if(sz<=9){
    int st=0,pow=1;
    for(int j=0;j<r;j++){
     st+=pow*min(2,popcount(set&(set>>(1<<j))&lows[j]));
     pow*=3;
    }
    if(sz<best[st])best[st]=sz;
   }
   if(!u)break;
  }
  return best;
 };
 array<unsigned,128> known{};
 for(int x:X){
  int rep=128,idx=-1;
  for(int i=0;i<cell;i++)if((x^cube[i])<rep){rep=x^cube[i];idx=i;}
  known[rep]|=1u<<idx;
 }
 array<int,81> dp; dp.fill(99);dp[0]=0;
 for(int c=0;c<128;c++){
  bool representative=true;
  for(int i=1;i<cell;i++)if((c^cube[i])<c){representative=false;break;}
  if(!representative)continue;
  const auto& b=local(known[c]);
  array<int,81> next;next.fill(99);
  for(int i=0;i<states;i++)if(dp[i]<=9)for(int j=0;j<states;j++)if(dp[i]+b[j]<=9){
   int out=0,pow=1,I=i,J=j;
   for(int k=0;k<r;k++){
    out+=pow*min(2,I%3+J%3);pow*=3;I/=3;J/=3;
   }
   next[out]=min(next[out],dp[i]+b[j]);
  }
  dp=next;
 }
 return dp[states-1]<=9;
}
''' + a + r'''
 if(exactDoubleCompletion){
  const int result=independentCubeCompletion(X);
  if(result>=0)return result;
 }
''')
sys.stdout.write(s)
