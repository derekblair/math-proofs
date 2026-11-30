#define EH_RICH_DIAGNOSTIC
#include "EH-rich.cpp"
int main(int argc,char**argv){
 if(argc!=6)return 2;
 init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 auto raw=P[4];vector<Part> assigned;for(auto p:raw)if(canThree(p))assigned.push_back(p);
 auto all=capMin4(raw),first=capMin4(assigned);map<pair<int,U>,vector<Part>> own;
 for(int om:{0,1})for(auto const&p:om?raw:assigned){
  auto const& w=om?all:first;
  auto i=find_if(w.begin(),w.end(),[&](auto const&b){return !(b.f&~p.f);});
  if(i==w.end())return 4;own[{om,i->f}].push_back(p);
 }
 F v,upper;
 ifstream live(argv[2]);unordered_set<F,Hash> active;
 while(live>>hex>>v.b[0]>>v.b[1]>>v.b[2]>>v.b[3])if(!active.insert(v).second)return 5;
 unordered_map<F,F,Hash> normals;
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 int cv[3][64][256];
 int ss0[]{15,15,30};int om0[]{0,1,1};
 for(int i:{0,1,2})for(int r=0;r<64;r++)for(int q=0;q<256;q++){
  int z=phys5(q,om0[i])^packed(ss0[i],r,true), x=z&3;
  cv[i][r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
 }
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 ifstream s(argv[3]);ofstream replay(argv[5]);unordered_map<F,C,Hash> roots;
 int shape,side;U b;
 uint64_t rows=0,chosen=0,probes=0,gated=0;
 while(s>>dec>>shape>>side>>hex>>b){
  int ss=shape%64,om=shape/64;int t=shape==15?0:shape==79?1:shape==94?2:-1;
  if(t<0||side<0||side>1||!own.contains({om,b}))return 6;++rows;
  for(U& x:v.b)if(!(s>>x))return 6;
  C knownC;
  for(auto &z:knownC.a){int a;if(!(s>>a)||a<1||a>=18)return 6;z=a;}
  for(U& x:upper.b)if(!(s>>x))return 6;
  auto [it,fresh]=normals.emplace(upper,F{});if(fresh)it->second=canon(upper);
  if(!active.contains(it->second))continue;++chosen;
  array<F,64> atoms{};auto & V=cv[t];
  if(!side){each(v,[&](int q){for(int i=0;i<64;i++)if(V[i][q]>=0)atoms[i].set(V[i][q]);});}
  else for(int i=0;i<64;i++)for(int q=0;q<256;q++)if(int z=V[i][q];z>=0&&(v.b[z>>6]>>(z&63)&1))atoms[i].set(q);
  for(auto const& t:own[{om,b}]){
   ++probes;F used;for(U q=t.f;q;q&=q-1)used.add(atoms[countr_zero(q)]);
   F m=tr(used,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|used.b[j]);
   if(!subGB(m,upper))return 7;
   if(!rich(m))continue;
   End R;for(int i=1;i<32;i++)R.c[i]=side?product[knownC.a[i>>1]][mono.c[i&1]]:product[cap5(knownC,insert(63^(1<<om),i))][t.c[insert(ss,i)]];
   auto d=side?(om?needY(R,t,ss):fast_demand(R,t,ss)):fast_demand(R,mono,1);
   if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;})||!enoughGB(d,m))continue;++gated;
   raise(roots[m],d);
   replay<<dec<<shape<<" "<<side<<" "<<hex<<t.f<<" ";for(U x:v.b)replay<<x<<" ";for(auto x:knownC.a)replay<<unsigned(x)<<" ";for(U x:m.b)replay<<x<<" ";replay<<"\n";
  }
 }
 vector<pair<F,C>> rr(roots.begin(),roots.end());sort(rr.begin(),rr.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[4]);for(auto [h,c]:rr){for(U x:h.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"E/H rich raw coarse rows "<<rows<<" with live roots "<<chosen<<" exact companion probes "<<probes<<" gated "<<gated<<" literal roots "<<rr.size()<<endl;
}
