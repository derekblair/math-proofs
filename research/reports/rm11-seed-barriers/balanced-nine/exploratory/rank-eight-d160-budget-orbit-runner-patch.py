#!/usr/bin/env python3
"""Add exact budget enumeration and restrict terminal replay to explicit orbit representatives."""
from pathlib import Path
import sys
s='#include <fstream>\n#include <sstream>\n'+Path(sys.argv[1]).read_text()
v='bool allPins;'
assert s.count(v)==1
s=s.replace(v,v+'\nset<vector<int>> limitSites;')
v='   if(meanScreen(sigma,q,C,up,p,smallpaired)){'
assert s.count(v)==1
s=s.replace(v,'''   if(getenv("R7_BUDGET_ONLY")){
    printf("BUDGET p=%d upper=%d pos=%d size=%zu",p,up,posID-1,X.size());
    for(int x:X)printf(" %d:%d",x,f[x]);
    puts("");
    continue;
   }
   if(!limitSites.empty()){
    vector<int> key=X;
    sort(key.begin(),key.end());
    if(!limitSites.contains(key))continue;
    printf("FILTERED p=%d",p);for(int v:key)printf(" %d",v);puts("");fflush(stdout);
   }
'''+v)
v='int main(int argc,char**argv){'
assert s.count(v)==1
s=s.replace(v,v+'''
 if(const char* x=getenv("R7_LOCAL_KEYS")){
  ifstream in(x);assert(in);string row;
  while(getline(in,row)){
   istringstream line(row);vector<int> s;int t;
   while(line>>t)s.push_back(t);
   assert(!s.empty()&&is_sorted(s.begin(),s.end())&&limitSites.insert(s).second);
  }
  assert(!limitSites.empty());
 }''')
print(s,end="")
