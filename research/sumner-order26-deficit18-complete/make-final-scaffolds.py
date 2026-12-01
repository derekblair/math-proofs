from pathlib import Path
import re,json,sys
P=['16[1,1,1,12[11[10]]]',
'16[1,1,13[12[11[10]]]]',
'16[1,14[1,12[11[10]]]]',
'16[15[1,1,12[11[10]]]]',
'16[15[1,13[12[11[10]]]]]',
'16[15[14[1,12[11[10]]]]]',
'16[1,14[13[12[11[10]]]]]']
def scaffold(text):
 q=list(filter(None,re.split(r'([\[\],])',text))); i=0
 arcs=[(0,1),(0,2)]; n=3
 def parse(v):
  nonlocal i,n
  d=int(q[i]); i+=1
  if i==len(q) or q[i]!='[':return d
  i+=1
  while True:
   w=n;n+=1;arcs.append((v,w));parse(w)
   s=q[i];i+=1
   if s==']':break
   assert s==','
  return d
 parse(1);assert i==len(q) and n==9 and len(arcs)==8
 return n,arcs
source=Path("small-tournaments.cpp").read_text()
new=source[:source.index("int main")]
new+="""
int main(){
 const vector<Test> targets={
"""
for key in P:
 n,A=scaffold(key)
 new+='{'+json.dumps(key)+','+str(n)+',{'+','.join('{'+str(a)+','+str(b)+'}' for a,b in A)+'}},\n'
new+="""
 };
 const vector<int> expected={0,1,1,2,4,12,56,456,6880,191536};
 vector<U> cur={0};
 for(int n=2;n<=9;n++){
  unordered_set<U> D;
  size_t cases=0;
  for(U key:cur)for(U e=0;e<(1ull<<(n-1));e++){ D.insert(canon(n,key|(e<<keybit(0,n-1))));cases++; }
  cur.assign(D.begin(),D.end());sort(cur.begin(),cur.end());assert((int)cur.size()==expected[n]);
  cout<<"isotypes "<<n<<' '<<cur.size()<<" extensions="<<cases<<endl;
 }
 for(const auto &T:targets){
  vector<U> bad,unique;
  for(U key:cur)if(!embeds(rows(9,key),9,T))bad.push_back(key);
  size_t tested=0,mis=0;
  for(U key:bad)for(U e=0;e<(1ull<<9);e++){
   U k=key|(e<<keybit(0,9)); tested++;
   if(!embeds(rows(10,k),10,T)){if(mis<5)cerr<<"miss "<<T.name<<' '<<k<<endl;mis++;}
  }
  cout<<T.name<<" bad9="<<bad.size()<<" extended="<<tested<<" bad10="<<mis<<endl;
 }
}
"""
Path("final-scaffolds.cpp").write_text(new)
