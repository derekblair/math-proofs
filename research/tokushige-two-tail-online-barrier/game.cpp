#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using T=std::array<int,3>;
using S=std::array<T,2>;
struct Action {int d; T a,b;};
static T hist(T input,int shift,int d){return {input[shift%3]-d,input[(shift+1)%3]-d,input[(shift+2)%3]-d};}
static std::vector<T> triples(int lo,int hi,int sum){
    std::vector<T> v;
    for(int x=lo;x<=hi;++x) for(int y=lo;y<=hi;++y) if(int z=sum-x-y;z>=lo&&z<=hi)v.push_back({x,y,z});
    return v;
}
int main(int argc,char**argv){
    const int a=argc>1?std::stoi(argv[1]):4,b=argc>2?std::stoi(argv[2]):5,maxd=argc>3?std::stoi(argv[3]):2;
    auto sa=triples(-a,a+1,1),sb=triples(-b,b+1,1);
    const int n=sb.size();
    std::vector<S> s;
    for(T x:sa) for(T y:sb)s.push_back({x,y});
    std::vector<Action> actions;
    for(int d=1;d<=maxd;++d) for(T x:triples(0,3*d,3*d))for(T y:triples(0,3*d,3*d))
        actions.push_back({d,x,y});
    auto norm = [](std::vector<T> const& v,T x){auto it=std::lower_bound(v.begin(),v.end(),x);return it!=v.end()&&*it==x?int(it-v.begin()):-1;};
    auto find = [&](S x){int f=norm(sa,x[0]),g=norm(sb,x[1]);return f<0||g<0?-1:f*n+g;};
    auto successor = [&](S x,Action h,int j) {
        T u=hist(h.a,j,h.d),v=hist(h.b,j,h.d);
        for(int c=0;c<3;++c){x[0][c]+=u[c];x[1][c]+=v[c];}
        return find(x);
    };
    auto print=[](T v){std::cout<<v[0]<<','<<v[1]<<','<<v[2];};
    std::vector<char> live(s.size(),1);
    std::vector<int> removed(s.size(),-1),reason(s.size(),-1);
    int initial=find({T{1,0,0},T{1,0,0}});
    std::cout<<"bounds "<<a<<' '<<b<<" maxd "<<maxd<<" states "<<s.size()<<" actions "<<actions.size()<<'\n';
    for(int i=1;;++i){
        auto next=live;
        for(int k=0;k<int(s.size());++k)if(live[k]){
            for(int ai=0;ai<int(actions.size());++ai){
                bool good=false;
                for(int j=0;j<3;++j){int p=successor(s[k],actions[ai],j);if(p>=0&&live[p]){good=true;break;}}
                if(!good){next[k]=0;removed[k]=i;reason[k]=ai;break;}
            }
        }
        std::cout<<"round "<<i<<" live "<<std::accumulate(next.begin(),next.end(),0)<<" initial "<<int(next[initial])<<'\n';
        if(next==live)break;
        live.swap(next);
    }
    if(!live[initial]){
        // A standalone refutation: every listed losing state's action forces
        // an out-of-box successor or a state of strictly smaller lose rank.
        std::vector<char> seen(s.size(),0);
        auto trace=[&](auto&&rec,int k)->void{
            if(k<0||seen[k])return;
            seen[k]=1;
            auto h=actions.at(reason.at(k));
            int p[3]={successor(s[k],h,0),successor(s[k],h,1),successor(s[k],h,2)};
            std::cout<<"lose "<<k<<" rank "<<removed[k]<<" state "; print(s[k][0]);std::cout<<' ';print(s[k][1]);std::cout<<" action "<<h.d<<' ';print(h.a);std::cout<<' ';print(h.b);std::cout<<" successors "<<p[0]<<' '<<p[1]<<' '<<p[2]<<'\n';
            for(int l:p){assert(l<0||(removed[l]>0&&removed[l]<removed[k]));rec(rec,l);}
        };
        trace(trace,initial);
    }
}
