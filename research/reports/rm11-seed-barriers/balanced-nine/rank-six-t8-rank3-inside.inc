// Included after the r_C=4 atlas; scan zero, one, and two H-side anomalies.
set<unsigned> spaces;
for(int p=1;p<32;p++)for(int q=p+1;q<32;q++)
 spaces.insert(1u|(1u<<p)|(1u<<q)|(1u<<(p^q)));
assert(spaces.size()==155);
array<map<array<int,3>,unsigned long long>,3> out;
array<uint64_t,3> lifts{};
for(auto [om,zm]:patterns){
 unsigned dm=~(om|zm);
 assert(popcount(om)==16&&popcount(dm)==4&&popcount(zm)==12);
 for(unsigned T:spaces){
  array<array<int,4>,8> X{};
  int cidx=0;
  for(unsigned free=~0u;free;){
   int x=countr_zero(free),j=0;
   for(unsigned b=T;b;b&=b-1){
    int y=x^countr_zero(b);
    X[cidx][j++]=y;
    free&=~(1u<<y);
   }
   ++cidx;
  }
  vector<int> O;
  unsigned omH=0;
  for(int a=0;a<32;a++){
   bool inside=true;
   for(unsigned b=T;b;b&=b-1)
    if(popcount(unsigned(a&countr_zero(b)))&1){inside=false;break;}
   if(inside)omH|=1u<<a;else O.push_back(a);
  }
  assert(O.size()==24);
  vector<vector<int>> terms{{}};
  for(int a:O)terms.push_back({a});
  for(int a:O)for(int b:O)if(a<b)terms.push_back({a,b});
  for(auto& S:terms){
   int l=S.size();
   unsigned TS=0;for(int a:S)TS|=1u<<a;
   // The first Fourier sign is fixed by a global sign.
   for(int sg=0;sg<(l==2?2:1);sg++){
    R t{};
    for(int x=0;x<32;x++)
     for(int j=0;j<l;j++){
      int e=(popcount(unsigned(x&S[j]))&1)^(j&&sg);
      t[x]+=1-2*e;
     }
    array<array<array<int,4>,3>,8> table{};
    array<int,8>L{};
    bool ok=true;
    for(int i=0;i<8;i++){
     for(int c=-1;c<=1;c++){
      array<int,4> P{};bool good=true;
      for(int j=0;j<4;j++){
       int x=X[i][j],r=(t[x]+c+4)%3-1;
       if((om>>x&1)&&!r){good=false;break;}
       if((dm>>x&1)&&r){good=false;break;}
       P[j]=(om>>x&1)?r:-2*r;
      }
      if(good)table[i][L[i]++]=P;
     }
     if(!L[i]){ok=false;break;}
    }
    if(!ok)continue;
    R v{};
    function<void(int,int)> rec=[&](int i,int opt){
     if(i<8){
      for(int k=0;k<L[i];k++){
       int extra=0;
       for(int j=0;j<4;j++){
        int x=X[i][j],u=table[i][k][j];
        v[x]=u;
        extra+=(zm>>x&1)&&u;
       }
       rec(i+1,opt+extra);
      }
      return;
     }
     auto W=v;fw(W);lifts[l]++;
     int f=0,g=0;
     for(int a=0;a<32;a++){
      int z=abs(W[a]);
      if(omH>>a&1){
       if(z!=2&&z!=6&&z!=10)return;
       f+=z==6;g+=z==10;
      }else if(z!=((TS>>a&1)?2:6))return;
     }
     int wt=24+2*opt;
     out[l][{wt,f,g}]++;
    };
    rec(0,0);
   }
  }
 }
}
assert((lifts==array<uint64_t,3>{8192,213504,3240960}));
for(int l=0;l<3;l++){
 assert(out[l].empty());
 cout<<"H terms "<<l<<" tested "<<lifts[l]<<'\n';
 for(auto [a,n]:out[l])cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<' '<<n<<'\n';
}
