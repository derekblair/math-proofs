from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='int ambientMinimum=0;'
s=s.replace(a,a+'\nvector<int> requiredDoublePairs;\nbool projectTwoPairs=false;')
a=' ++scalar;\n int radical,half;'
assert s.count(a)==1
s=s.replace(a,r'''
 if(projectTwoPairs){
  U poss=0;
  if(k==8)for(int y=0;y<128;y++)if(a[y]&&find(X.begin(),X.end(),y)==X.end())poss|=U(1)<<y;
  for(int d:requiredDoublePairs){
   int seen=0;
   U add=0;
   for(int x:X){
    int y=x^d;
    if(find(X.begin(),X.end(),y)!=X.end())seen+=(x<y);
    else add|=U(1)<<y;
   }
   if(seen>=2)continue;
   if(seen<1||k==9)return;
   poss&=add;
   if(!poss)return;
  }
 }
'''+a)
a=' H(v);'
assert s.count(a)==1
s=s.replace(a,r'''
 projectTwoPairs=getenv("R9_PROJECTED_TWO_PAIRS")!=nullptr;
 if(projectTwoPairs){
  assert(TOTAL==9&&SIZ==12&&cap==0&&(k==8||k==9));
  for(int d=1;d<128;d++){
   int h=0;for(int x:spectralSites)h+=chi(x,d)<0;
   if(min(h,SIZ-h)<=2)requiredDoublePairs.push_back(d);
  }
 }
'''+a)
print(s,end="")
