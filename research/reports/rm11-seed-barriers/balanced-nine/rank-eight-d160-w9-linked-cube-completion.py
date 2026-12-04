#!/usr/bin/env python3
"""Link projected cube completion to actual opposite-side correction choices."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="#include <fstream>"
assert s.count(a)==1
s=s.replace(a,a+"\n#include <map>")
a="bool exactDoubleCompletion=false;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool linkCubeCorrections=false;")
a="int independentCubeCompletion(const vector<int>& X){"
assert s.count(a)==1
s=s.replace(a,"int independentCubeCompletion(const vector<int>& X,U allowedCorr=~U(0)){\n if(pc(allowedCorr)<9)return 0;\n for(int x:X)if(!(allowedCorr>>x&1))return 0;")
a=" static array<vector<array<unsigned char,81>>,5> tab;\n static array<vector<bool>,5> ready;\n if(tab[r].empty()){tab[r].resize(1u<<cell);ready[r].resize(1u<<cell);}"
assert s.count(a)==1
s=s.replace(a," static array<map<uint32_t,array<unsigned char,81>>,5> tab;\n if(tab[r].size()>8192)tab[r].clear();")
a=" auto local=[&](unsigned known)->const array<unsigned char,81>&{\n  auto& best=tab[r][known];\n  if(ready[r][known])return best;\n  ready[r][known]=true;best.fill(99);\n  unsigned avail=full^known;"
assert s.count(a)==1
s=s.replace(a,r'''
 auto local=[&](unsigned known,unsigned allowed)->const array<unsigned char,81>&{
  assert((known&~allowed)==0);
  const uint32_t key=uint32_t(known)|(uint32_t(allowed)<<cell);
  auto [it,fresh]=tab[r].try_emplace(key);
  auto& best=it->second;
  if(!fresh)return best;
  best.fill(99);
  unsigned avail=allowed&~known;
''')
a=" const unsigned full=(1u<<cell)-1;"
assert s.count(a)==1
s=s.replace(a,"")
a="  const auto& b=local(known[c]);"
assert s.count(a)==1
s=s.replace(a,r'''
  unsigned possible=0;
  for(int i=0;i<cell;i++)if(allowedCorr>>(c^cube[i])&1)possible|=1u<<i;
  const auto& b=local(known[c],possible);
''')
a="    if(need<0||need>left||corr>freeCorr)return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(linkCubeCorrections&&!p&&!requiredDoublePairs.empty()&&
       (left<=18||!in||(left%5==0&&corr>0))){
     // Only P sites are actual opposite corrections. The Z part
     // of L describes ordinary sign reversals, not new corrections.
     vector<int> fixed=X;
     U eligible=0;
     for(int x=0;x<128;x++)if(a[x])eligible|=U(1)<<x;
     for(size_t i=0;i<P.size();i++){
      if(in>>i&1)fixed.push_back(P[i]);
      else if(!(avail>>i&1))eligible&=~(U(1)<<P[i]);
     }
     if(independentCubeCompletion(fixed,eligible)==0)return false;
    }
''')
a=' exactDoubleCompletion=getenv("R9_EXACT_DOUBLE_COMPLETION")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+r'''
 linkCubeCorrections=getenv("R9_LINK_CUBE_CORRECTIONS")!=nullptr;
 if(linkCubeCorrections)assert(exactDoubleCompletion);
''')
sys.stdout.write(s)
