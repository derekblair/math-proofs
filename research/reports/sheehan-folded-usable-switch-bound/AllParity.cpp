#include<bits/stdc++.h>
using namespace std;
int n; vector<int> p,q; vector<vector<int>> cuts; vector<int> masks; long long tested;
struct DS{int p[64];DS(){iota(p,p+64,0);}int f(int x){return p[x]==x?x:p[x]=f(p[x]);}bool add(int x,int y){x=f(x);y=f(y);if(x==y)return false;p[x]=y;return true;}};
void test(){bool id=true;for(int i=0;i<n;i++){p[i]=n-1-q[i];id &= p[i]==i;}if(id)return;tested++;
 for(int i=0;i<n-1;i++) if(p[i]==p[i+1]+1)return;
 for(int s:masks){int t=0;for(int a=s;a;a&=a-1)t|=1<<p[__builtin_ctz(a)];if(cuts[t].empty())continue;
 DS d; int A=cuts[s][0],B=cuts[t][0];for(int i=0;i<n-1;i++){if(!(A>>i&1))d.add(i,i+1);if(!(B>>i&1))d.add(n+i,n+i+1);}
 bool valid=true;for(int a=s;a;a&=a-1){int i=__builtin_ctz(a);if(!d.add(i,n+p[i])){valid=false;break;}}
 if(valid && d.f(0)!=d.f(n))return;
 }
 cout<<"FAIL "<<n;for(int x:p)cout<<" "<<x;cout<<endl;exit(1);
}
void gen(int S){if(!S){test();return;}int i=__builtin_ctz(S);S^=1<<i;
 if(!(n%2==0)){q[i]=i;gen(S);}
 for(int t=S;t;t&=t-1){int j=__builtin_ctz(t);if((i+j+n)%2!=1)continue;q[i]=j;q[j]=i;gen(S^(1<<j));}}
int main(int ac,char**av){n=atoi(av[1]);p.resize(n);q.resize(n);cuts.resize(1<<n);
 for(int s=1;s<1<<n;s++){int t=s,A=0;while(t){int i=__builtin_ctz(t);if(!(t>>(i+1)&1))break;A|=1<<i;t^=3<<i;}if(!t){cuts[s]={A};masks.push_back(s);}}
 vector<int>a,b;for(int i=0;i<n;i++)(i%2?b:a).push_back(i);
 do{do{for(int i=0;i<n;i++)q[i]=n-1-(i%2?b:a)[i/2];test();}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));cout<<n<<" tested "<<tested<<endl;}
