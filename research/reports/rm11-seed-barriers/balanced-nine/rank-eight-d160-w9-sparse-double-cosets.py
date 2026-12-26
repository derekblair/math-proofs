#!/usr/bin/env python3
"""Use the sparse coset shape of doubled directions from six known Sidon sites."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="bool orientedOccupancy=false;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool sixDoubledSparsity=false;")
a="  vector<pair<U,int>> occupancyCuts;"
assert s.count(a)==1
s=s.replace(a,a+r'''
  struct SparseCut{U side;int floor,coset;};
  vector<SparseCut> sparseCuts;
  array<int,7> correctionBasis{};
  bool sparse=sixDoubledSparsity&&TOTAL==9&&k==6&&p==0&&X.size()==6;
  if(sparse){
   U seen=0;
   for(int x:X)for(int y:X)if(x<y){
    const U bit=U(1)<<(x^y);
    if(seen&bit)sparse=false;
    seen|=bit;
   }
   for(int x:X){
    int d=x^X.front();
    for(int i=6;i>=0;i--)if(d>>i&1){
     if(correctionBasis[i])d^=correctionBasis[i];
     else{correctionBasis[i]=d;break;}
    }
   }
  }
  auto reduceCoset=[&](int d){
   for(int i=6;i>=0;i--)if(d>>i&1)d^=correctionBasis[i];
   return d;
  };
''')
a="   occupancyCuts.emplace_back(b,bound);"
assert s.count(a)==1
s=s.replace(a,a+r'''
   if(sparse){
    const int c=reduceCoset(d);
    if(c)sparseCuts.push_back({b,12-a,c});
   }
''')
a="  auto geometryOK=[&](U one,U two,U forced){"
assert s.count(a)==1
s=s.replace(a,r'''
  auto sparseOK=[&](auto&& can){
   array<int,128> count{};
   array<int,3> active{};
   int total=0,n=0;
   for(const auto &q:sparseCuts)if(!can(q.side,q.floor)){
    if(++total>6)return false;
    if(!count[q.coset]){
     if(n==3)return false;
     active[n++]=q.coset;
    }
    ++count[q.coset];
   }
   if(n>=2&&total!=n)return false;
   if(n==3&&(active[0]^active[1]^active[2])!=0)return false;
   return true;
  };
'''+a)
a="   for(auto [side,bound]:occupancyCuts){\n    const int hi="
assert s.count(a)==1
s=s.replace(a,"   auto can=[&](U side,int bound){\n    const int hi=")
a="    if(hi<bound||hi2<bound||lo>m-bound||lo2>m-bound||hi+hi2<m||lo+lo2>m)return false;\n   }\n   return true;"
assert s.count(a)==1
s=s.replace(a,r'''
    return hi>=bound&&hi2>=bound&&lo<=m-bound&&lo2<=m-bound&&hi+hi2>=m&&lo+lo2<=m;
   };
   for(auto [side,bound]:occupancyCuts)if(!can(side,bound))return false;
   return sparseOK(can);
''')
a="     bool pass=true;\n     for(auto [side,bound]:occupancyCuts){"
assert s.count(a)==1
s=s.replace(a,"     auto can=[&](U side,int bound){")
a="      if(max({0,slots-(pc(triple)-t),needHere})>min({slots,t,slots-needOther})){\n       pass=false;break;\n      }\n     }\n     if(pass)return true;"
assert s.count(a)==1
s=s.replace(a,r'''
      return max({0,slots-(pc(triple)-t),needHere})<=min({slots,t,slots-needOther});
     };
     bool pass=true;
     for(auto [side,bound]:occupancyCuts)if(!can(side,bound)){pass=false;break;}
     if(pass&&sparseOK(can))return true;
''')
a=' orientedOccupancy=getenv("R7_ORIENTED_OCCUPANCY")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+'\n sixDoubledSparsity=getenv("R9_SIX_DOUBLED_SPARSITY")!=nullptr;')
sys.stdout.write(s)
