struct Ceiling { F f; C cap; };
struct Thin5 {
 F name;
 vector<int> f;
 C cap;
 vector<Ceiling> members;
};
F ord(F f){
 F g;each(f,[&](int q){int x=0,p=q>>4,v=q&15;for(int j=0;j<4;j++)x|=((v>>j&1)+2*(p>>j&1))<<(2*j);g.set(x);});return g;
}
bool containsF(F a,F b){for(int k=0;k<4;k++)if(b.b[k]&~a.b[k])return false;return true;}
vector<Thin5> buildThin(char const* name){
 ifstream f(name);F q;C c;int n=0;vector<Ceiling> R;
 while(f>>hex>>q.b[0]>>q.b[1]>>q.b[2]>>q.b[3]){
  for(int i=0;i<16;i++){int d;f>>hex>>d;c.a[i]=d;}
  if(!rich(q)&&support(q)==31)R.push_back({q,c});++n;
 }
 assert(n==3257 && R.size()==3257);sort(R.begin(),R.end(),[](auto a,auto b){return pair{a.f.size(),a.f}<pair{b.f.size(),b.f};});
 vector<pair<F,int>> exact;
 map<F,int> ids; vector<Thin5> V;
 for(auto [f,c]:R){
  auto it=find_if(exact.begin(),exact.end(),[&](auto a){return containsF(f,a.first);});
  if(it!=exact.end())continue;
  for(int i=0;i<120;i++){
   F g=tr(f,pl[i]);
   if(ids.contains(g))continue;
   ids[g]=V.size();exact.emplace_back(g,V.size());
   Thin5 s;s.name=g;each(ord(g),[&](int x){s.f.push_back(x);});V.push_back(move(s));
  }
 }
 for(auto [f,c]:R){
  auto it=find_if(exact.begin(),exact.end(),[&](auto a){return containsF(f,a.first);});
  assert(it!=exact.end());
  for(int p=0;p<120;p++){
   auto idx=ids.at(tr(it->first,pl[p]));auto &v=V[idx];
   auto d=cp(c,p);raiseMap(v.cap,d);
   v.members.push_back({ord(tr(f,pl[p])),d});
  }
 }
 cerr<<"thin support5 canonical "<<R.size()<<" labelled lower stencils "<<V.size()<<endl;
 return V;
}
int d5(Thin5 const &v,int h){return h<16?v.cap.a[h]:swapped[v.cap.a[31^h]];}
End graftThin(End const&e,int marks,Thin5 const&v){
 End a;
 for(int m=1;m<32;m++)a.c[m]=product[e.c[m]][d5(v,insert(marks,m))];
 int pal[4]{0,2,1,3};
 for(int w=0;w<16;w++)for(U S=e.f[w];S;S&=S-1){
  int z=64*w+countr_zero(S),q=0;
  for(int i=0;i<5;i++)q|=pal[z>>(2*i)&3]<<(2*i);
  for(int b:v.f){
   int y=q^packed(marks,b,false),r=flip6(y);
   a.f[y>>6]|=1ull<<(y&63);a.f[r>>6]|=1ull<<(r&63);
  }
 }
 return a;
}
