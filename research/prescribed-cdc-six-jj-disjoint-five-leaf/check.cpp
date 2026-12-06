#include "helpers.cpp"
bool subset(F const&a,F const&b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initJ();
 set<F>A;vector<F>Thin;F f;ifstream in(argv[1]);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;}
  if(support(f)!=31||hats(f)||cabs(f))continue;Thin.push_back(f);
  if(f.size()==16)for(int p=0;p<120;p++)A.insert(tr(f,pl[p]));
 }
 if(A.size()!=105||Thin.size()!=3257)return 3;
 ofstream out(argv[2]);for(auto a:A){for(U w:a.b)out<<hex<<w<<" ";out<<"\n";}
 uint64_t poss=0;for(auto a:Thin)poss+=any_of(A.begin(),A.end(),[&](F const&b){return subset(b,a);});
 vector<Wide>L,R;for(auto a:A)for(auto b:A){L.push_back(compileJ(0,1,a,b));R.push_back(compileJ(2,3,a,b));}
 uint64_t total=0,miss=0;
 for(auto const&a:L)for(auto const&b:R){
  ++total;bool yes=false;for(int k=0;k<16;k++)if(a[k]&b[k]){yes=true;break;}
  miss+=!yes;
 }
 cout<<"literal min16 "<<A.size()<<" canonical with a min16 stencil "<<poss<<" / "<<Thin.size()<<endl;
 cout<<"exact disjoint no-cut joins "<<total<<" misses "<<miss<<endl;
 return miss!=0;
}
