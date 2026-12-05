#define main original_main
#include "factor_search.cpp"
#undef main
#include <map>
#include <set>
int main(int argc,char**argv){
 assert(argc==9);
 string folder=argv[1], mode=argv[2];
 int pos0=stoi(argv[3]);
 array<int,5> choices;
 for(int i=0;i<5;i++)choices[i]=stoi(argv[4+i]);
 ifstream tpl(folder+"/templates.bin",ios::binary);
 for(int&x:tags)x=tpl.get();
 for(auto& a:factor)for(auto& b:a)for(L& l:b)tpl.read((char*)l.data(),4);
 array<L,130> D;
 ifstream inp(folder+"/"+mode+".bin",ios::binary);inp.seekg(340LL*pos0);
 assert(inp.read((char*)D.data(),340));
 for(int p=0;p<5;p++)copy(begin(factor[p][choices[p]]),end(factor[p][choices[p]]),D.begin()+85+9*p);
 cout<<"RAW "<<mode<<' '<<pos0<<endl;
 for(L x:D){for(int u:x)cout<<u<<' ';cout<<'\n';}
 U joins[40][40]={};array<U,130> marks{};
 for(int q=0;q<130;q++){
  L x=D[q];
  for(int u:x)marks[q]|=U(1)<<u;
  assert(popcount(marks[q])==4);
  for(int i:x)for(int j:x)if(i!=j){
   assert(joins[i][j]==0);
   joins[i][j]=marks[q];
  }
  for(int p=0;p<5;p++){
   int a=0; for(int i:x)a+=tags[i]>>p&1;
   assert(a==1||a==4);
  }
 }
 for(int i=0;i<40;i++)for(int j=i+1;j<40;j++)assert(joins[i][j]);
 Gate test;
 int unmatchedBad=0,matchedBad=0,nT=0;
 for(int p=0;p<5;p++){
  int n=0;for(int i=0;i<40;i++)pos[p][i]=(tags[i]>>p&1)?-1:n++;
  assert(n==27);
  for(int j=0;j<130;j++){
   const L x=D[j];
   if(!all_of(x.begin(),x.end(),[p](int u){return tags[u]>>p&1;}))continue;
   nT++;
   int inter=31;for(int u:x)inter&=tags[u];
   bool matched=popcount((unsigned)inter)==2;
   array<int,40> role;int h=0;for(int i=0;i<40;i++)role[i]=((tags[i]>>p&1)&&!(marks[j]>>i&1))?h++:-1;
   assert(h==9);
   Gate::Key K;array<int,9> fill{};
   for(L y:D){
    int c=-1,f=0;unsigned nm=0;
    for(int z:y)if(tags[z]>>p&1){c=z;f++;}else nm|=1u<<pos[p][z];
    if(f==1&&role[c]>=0){int s=role[c];assert(fill[s]<9);K.data[9*s+fill[s]++]=nm;}
   }
   assert(all_of(fill.begin(),fill.end(),[](int z){return z==9;}));
   if(!test.solve(K)){
    cout<<"REJECT "<<(matched?"matched":"unmatched")<<" plane "<<p<<" omitted "<<j<<endl;
    if(matched)matchedBad++;else unmatchedBad++;
   }
  }
 }
 assert(nT==65);
 array<int,130> tally{};set<U> subplanes;
 for(int j=0;j<130;j++)for(int a=0;a<40;a++)if(!(marks[j]>>a&1)){
  U plane=0;for(int i:D[j])plane|=joins[i][a];
  assert(popcount(plane)==13);
  bool closed=true;
  for(U x=plane;x&&closed;x&=x-1)for(U y=x&(x-1);y;y&=y-1)
   if((joins[countr_zero(x)][countr_zero(y)]&plane)!=joins[countr_zero(x)][countr_zero(y)]){closed=false;break;}
  if(closed&&subplanes.insert(plane).second)
   for(int s=0;s<130;s++)if((marks[s]&plane)==marks[s])tally[s]++;
 }
 int cap=*max_element(tally.begin(),tally.end());
 cout<<"ASSESS "<<mode<<' '<<pos0<<" oriented tests "<<nT<<" matched failures "<<matchedBad<<" unmatched failures "<<unmatchedBad<<" closed planes "<<subplanes.size()<<" maximum line multiplicity "<<cap<<endl;
}
