#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
constexpr int MaxN=30;
int n,L;
using G=array<U,MaxN>;
U ok=0;
using Num=uint64_t;
Num visits=0;
bool forbidden2(const G& a,int v,int e,U used,int l){
    if(l==2)return (a[v]&a[e]&~used)!=0;
    if(l==1)return (a[v]&(1u<<e))!=0;
    for(U p=a[v]&~used;p;p&=p-1){int j=__builtin_ctz(p);if(forbidden2(a,j,e,used|(1u<<j),l-1))return true;}return false;
}
bool bad_portal(const G &a,int v,U used,int l){
    if(v==L)return ((ok>>l)&1u)==0;
    for(U p=a[v]&~used;p;p&=p-1){int j=__builtin_ctz(p);if(bad_portal(a,j,used|(1u<<j),l+1))return true;}return false;
}
array<vector<int>,MaxN> chords;
bool addok(G& a,int i,int j){
    U seen=(1u<<i)|(1u<<j);
    for(int d:{3,7,15})if(forbidden2(a,i,j,seen,d))return false;
    a[i]|=1u<<j;a[j]|=1u<<i;
    if(bad_portal(a,0,1,0)){a[i]^=1u<<j;a[j]^=1u<<i;return false;}
    return true;
}
bool dfs(G&a){
    ++visits;
    int p=-1,best=100;
    array<vector<int>,MaxN> avail;
    for(int i=0;i<n;i++){
        if(__builtin_popcount(a[i])>=(i==0||i==L?2:3))continue;
        for(int j:chords[i])if(!(a[i]>>j&1u) && ((j!=0&&j!=L)||__builtin_popcount(a[j])==1)){
            G t=a;
            if(addok(t,i,j))avail[i].push_back(j);
        }
        int c=(int)avail[i].size();
        if(!c)return false;
        if(c<best){p=i;best=c;}
    }
    if(p==-1){
        cout<<"HARD "<<visits<<": ";for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a[i]>>j&1u)cout<<i<<"-"<<j<<" ";cout<<"\n";return true;
    }
    for(int j:avail[p]){a[p]|=1u<<j;a[j]|=1u<<p;if(dfs(a))return true;a[p]^=1u<<j;a[j]^=1u<<p;}
    return false;
}
using Group=pair<int,vector<U>>;
vector<Group> choice;
Num nodes=0,seeds=0,hard=0;
void arms(G&a,size_t k){
    ++nodes;
    if(k==choice.size()){++seeds;if(dfs(a))++hard;return;}
    const auto& [u,opts]=choice[k];
    for(U B:opts){
        bool pass=true;
        G t=a;
        for(U X=B;X;X&=X-1){
            int v=__builtin_ctz(X);
            if((v==0||v==L)&&__builtin_popcount(t[v])>1){pass=false;break;}
            if(!addok(t,u,v)){pass=false;break;}
        }
        if(pass)arms(t,k+1);
    }
}
bool dy(int x){return x>=4&&(x&(x-1))==0;}
int main(int argc,char**argv){
  if(argc<4)return 2;
  n=atoi(argv[1]);L=atoi(argv[2]);
  if(n<25||n>30||L<18||L>=n)return 2;
  vector<int> mate;
  for(int i=4;i<argc;i++)mate.push_back(atoi(argv[i]));
  ok=0;
  if(string(argv[3])=="literal"){
    if(mate.empty())return 2;
    for(int l:mate){if(l<3||l>=n||l==29)return 2;ok|=1u<<l;}
  }else{
    if(string(argv[3])!="partner"||mate.empty())return 2;
    for(int l=3;l<n&&l<=27;l++){
      bool pass=true;
      for(int j:{3,5,6,8})if(dy(l+j))pass=false;
      for(int m:mate)for(int j:{6,8,9})if(dy(l+m+j))pass=false;
      if(pass)ok|=1u<<l;
    }
  }
  assert(ok>>L&1u);
  cout<<"PROFILE";for(int i=0;i<n;i++)if(ok>>i&1u)cout<<" "<<i;cout<<endl;
  for(int i=0;i<=L;i++)for(int j=i+2;j<=L;j++){
    int d=j-i;
    if((ok>>(L+1-d)&1u)&&d!=3&&d!=7&&d!=15){chords[i].push_back(j);chords[j].push_back(i);}
  }
  vector<U> attachment{0};
  for(int i=0;i<=L;i++){
    size_t sz=attachment.size();
    for(size_t j=0;j<sz;j++){
      U x=attachment[j];bool pass=true;
      for(U y=x;y;y&=y-1){
        int d=i-__builtin_ctz(y);
        if(!(ok>>(L+2-d)&1u)||dy(d+2)){pass=false;break;}
      }
      if(pass)attachment.push_back(x|(1u<<i));
    }
  }
  cout<<"attachments "<<attachment.size()<<endl;
  int k=n-L-1;
  G a; int skeletons=0; string row;
  while(getline(cin,row)){
    istringstream u(row);
    vector<U> old(k);
    for(U &z:old)if(!(u>>z))return 3;
    int tail;if(u>>tail)return 3;
    a.fill(0);
    for(int i=0;i<L;i++){a[i]|=1u<<(i+1);a[i+1]|=1u<<i;}
    for(int i=0;i<k;i++)a[L+1+i]=old[i]<<(L+1);
    vector<int> remaining,done;
    for(int i=0;i<k;i++)remaining.push_back(i);
    while(!remaining.empty()){
      auto rank=[&](int u){int adjacent=0;for(int v:done)adjacent+=(old[u]>>v)&1u;return make_tuple(-adjacent,__builtin_popcount(old[u]),u);};
      auto at=min_element(remaining.begin(),remaining.end(),[&](int u,int v){return rank(u)<rank(v);});
      done.push_back(*at);remaining.erase(at);
    }
    choice.clear();bool pass=true;
    for(int i:done){
      vector<U> all;int need=3-__builtin_popcount(old[i]);
      for(U m:attachment)if(__builtin_popcount(m)>=need)all.push_back(m);
      if(all.empty()){pass=false;break;}
      choice.push_back({L+1+i,move(all)});
    }
    ++skeletons;
    if(pass)arms(a,0);
    if(skeletons%100==0)cout<<"SAMPLE skeletons "<<skeletons<<" nodes "<<nodes<<" seeds "<<seeds<<" hard "<<hard<<endl;
  }
  cout<<"TOTAL skeletons "<<skeletons<<" nodes "<<nodes<<" seeds "<<seeds<<" hard "<<hard<<" chord visits "<<visits<<endl;
  return hard?1:0;
}
