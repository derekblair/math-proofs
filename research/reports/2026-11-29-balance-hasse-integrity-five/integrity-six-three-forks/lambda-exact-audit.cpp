#define SIGEXACT_NO_DRIVER
#include "signature-exact-general.cpp"
string dec(Wide t){if(!t)return "0";string a;for(;t;t/=10)a+=(char)('0'+t%10);reverse(a.begin(),a.end());return a;}
int main(){
 setup();array<int,3> p={0,1,2};int h=0;
 do{
  for(int z=0;z<729;z++){int a[]={z/81,z/9%9,z%9};if(a[p[0]]<a[p[1]]&&a[p[1]]<a[p[2]])chamberOrder[z]=h;}
  Pfx[0][h++]={{0,1}};
 }while(next_permutation(p.begin(),p.end()));
 ifstream f("major3");int n,m;f>>n>>m;vsz.resize(n);
 for(int i=0;i<n;i++){int d;f>>d;V Q(d);for(int &x:Q)f>>x;vsz[i]=d-3;init1(Q);}
 for(int k;cin>>k;){
  vector<int>A(k);int s=0;for(int &i:A)cin>>i,s+=vsz[i];
  PF p=Pfx[0];for(int i:A)p=pi(p,types[i]);
  cout<<dec(total(p,s));
  for(int i=0;i<k;i++){
   auto q=divideP(p,types[A[i]]);
   for(auto &e:event[A[i]])cout<<" "<<i<<","<<i<<","<<e.x<<","<<e.y<<":"<<dec(condition(q,e.p,s));
   for(int j=i+1;j<k;j++){
    auto r=divideP(q,types[A[j]]);
    for(auto &e:jnt(A[i],A[j]))cout<<" "<<i<<","<<j<<","<<e.x<<","<<e.y<<":"<<dec(condition(r,e.p,s));
   }
  }
  cout<<"\n";
 }
}
