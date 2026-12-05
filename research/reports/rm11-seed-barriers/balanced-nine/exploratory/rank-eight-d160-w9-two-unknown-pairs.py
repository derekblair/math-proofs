from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
old=' if(projectTwoPairs){\n  U poss=0;'
assert s.count(old)==1
s=s.replace(old,r'''
 if(projectTwoPairs&&k==7){
  U eligible=0,known=0;
  for(int x:X)known|=U(1)<<x;
  for(int y=0;y<128;y++)if(a[y]&&!(known>>y&1))eligible|=U(1)<<y;
  vector<pair<int,U>> oneNeeded;
  for(int d:requiredDoublePairs){
   int count=0;
   U sites=0;
   for(int x:X){
    const int y=x^d;
    if(known>>y&1)count+=x<y;
    else sites|=U(1)<<y;
   }
   if(!count)eligible&=sites; // both new sites must supply a cross-pair
   if(count==1)oneNeeded.emplace_back(d,sites);
  }
  if(pc(eligible)<2)return;
  if(!oneNeeded.empty()){
   bool pass=false;
   for(U u=eligible;u&&!pass;){
    int x=tz(u);u&=u-1;
    for(U v=u;v;v&=v-1){
     int y=tz(v);
     bool ok=true;
     for(auto [d,m]:oneNeeded)if(!(m&((U(1)<<x)|(U(1)<<y)))&&(x^y)!=d){ok=false;break;}
     if(ok){pass=true;break;}
    }
   }
   if(!pass)return;
  }
 }else'''+old)
s=s.replace('&&(k==8||k==9));','&&(k==7||k==8||k==9));')
print(s,end="")
