// Graceful labels for connected cubic graph6 instances; positive output only.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <sstream>
#include <limits>
#include <vector>

using Mask=uint64_t;
constexpr int maxn=22;
constexpr int maxm=33;
constexpr Mask bit(int z){return Mask(1)<<z;}
struct Graph {
    int n=0,m=0,split=0,root0=0,root1=0,t=0;
    bool flip=false;
    bool allow(int a,int b,int d) const {
        if(!d)return false;
        if(!split)return true;
        if((a<split)!=(b<split))return d==t;
        if(d==t)return false;
        return d<t || ((a>=split)!=flip);
    }
    std::vector<std::pair<int,int>> es;
    std::array<std::vector<int>,maxn> adj;
    explicit Graph(const std::string& s) {
        n=int(s.at(0))-63;
        assert(n>=4&&n<=maxn&&n%2==0);
        int b=0;
        for(int v=1;v<n;++v) for(int u=0;u<v;++u,++b) {
            int c=s.at(1+b/6)-63;
            assert(c>=0&&c<64);
            if((c>>(5-b%6))&1) {
                es.push_back({u,v}); adj[u].push_back(v); adj[v].push_back(u);
            }
        }
        assert(int(s.size())==1+(b+5)/6);
        m=es.size();
        assert(m==3*n/2);
        for(int v=0;v<n;++v)assert(adj[v].size()==3);
        Mask b0=1;
        for(int i=0;i<n;++i)for(auto [x,y]:es)
            if((b0&bit(x))||(b0&bit(y)))b0|=bit(x)|bit(y);
        assert(std::popcount(b0)==n);
    }
};
struct State {
    Mask labels=0,colours=0;
    std::array<int,maxn> val;
    int size=0;
    State(){ val.fill(-1);}
    bool place(const Graph& g,int v,int x) {
        if(val[v]>=0) return val[v]==x;
        if(labels&bit(x))return false;
        Mask c=colours;
        for(int u:g.adj[v]) if(val[u]>=0) {
            int d=std::abs(val[u]-x);
            if((c&bit(d)) || !g.allow(u,v,d)) return false;
            c|=bit(d);
        }
        ++size; labels|=bit(x); colours=c; val[v]=x;
        return true;
    }
};
struct Solver {
    const Graph& g;
    uint64_t nodes=0,limit;
    bool capped=false;
    State sol;
    explicit Solver(const Graph& g,uint64_t lim): g(g),limit(lim){}
    Mask domain(const State&s,int v) const {
        if(s.val[v]>=0)return bit(s.val[v]);
        Mask cand=(bit(g.m+1)-1)&~s.labels,res=0;
        while(cand) {
            int x=std::countr_zero(cand); cand&=cand-1;
            Mask c=s.colours; bool ok=true;
            for(int u:g.adj[v])if(s.val[u]>=0) {
                auto b=bit(std::abs(s.val[u]-x));
                if((c&b)||!g.allow(u,v,std::abs(s.val[u]-x))){ok=false;break;}
                c|=b;
            }
            if(ok)res|=bit(x);
        }
        return res;
    }
    bool go(const State& s){
        if(++nodes>limit){capped=true;return false;}
        if(s.size==g.n){sol=s; return true;}
        std::array<Mask,maxn> dom{};
        Mask free=(bit(g.m+1)-1)&~s.labels;
        int best=g.m+2,vbest=-1,bestKnown=0;
        for(int v=0;v<g.n;++v) {
            if(s.val[v]>=0){dom[v]=bit(s.val[v]);continue;}
            int k=0;
            for(int u:g.adj[v]) k+=(s.val[u]>=0);
            dom[v]=k?domain(s,v):free;
            int c=std::popcount(dom[v]);
            if(!c)return false;
            if(c<best||(c==best&&k>bestKnown)){best=c;bestKnown=k;vbest=v;}
        }
        int chosen=-1;
        // Every unused color must occur; branch on a rare edge realization.
        for(int d=g.m;d>=1;--d) if(!(s.colours&bit(d))) {
            int opts=0;
            for(auto [a,b]:g.es) if((s.val[a]<0||s.val[b]<0)&&g.allow(a,b,d)){
                opts+=std::popcount(dom[a]&(dom[b]>>d));
                opts+=std::popcount(dom[b]&(dom[a]>>d));
                if(opts>=best)break;
            }
            if(!opts) return false;
            if(opts<best){best=opts;chosen=d;}
        }
        if(chosen<0) {
            Mask m=dom[vbest];
            while(m) {
                int x=std::countr_zero(m); m&=m-1;
                State t=s;
                if(t.place(g,vbest,x)&&go(t))return true;
                if(capped)return false;
            }
        } else {
            for(auto [a,b]:g.es) if((s.val[a]<0||s.val[b]<0)&&g.allow(a,b,chosen))
                for(int dir=0;dir<2;++dir) {
                    if(dir)std::swap(a,b);
                    Mask m=dom[a]&(dom[b]>>chosen);
                    while(m) {
                        int x=std::countr_zero(m); m&=m-1;
                        State t=s;
                        if(t.place(g,a,x)&&t.place(g,b,x+chosen)&&go(t))return true;
                        if(capped)return false;
                    }
                }
        }
        return false;
    }
    bool run(){
        // Use the 0,m edge and complement symmetry.
        for(auto [a,b]:g.es) {
            if(!g.allow(a,b,g.m))continue; State s; if(!s.place(g,a,0)||!s.place(g,b,g.m))continue;
            if(go(s))return true;
            if(capped)return false;
        }
        return false;
    }
};

int main(int argc,char** argv){
 uint64_t lim=argc>1?std::stoull(argv[1]):std::numeric_limits<uint64_t>::max()-1;
 int mode=argc>2?std::stoi(argv[2]):-1;
 std::string line;
 while (std::getline(std::cin,line)){
  std::istringstream in(line); std::string s,g1,g2; int cut,r0,r1,t0,t1;
  in>>s>>cut>>r0>>r1>>t0>>t1>>g1>>g2;
  Graph g(s); g.split=cut;
  std::cout<<line;
  for(int f=0;f<2;++f){
   if(mode>=0&&mode!=f)continue;
   g.flip=f; g.t=f?t1:t0;
   Solver sl(g,lim); bool ok=sl.run();
   std::cout<<" | "<<f<<":"<<(ok?"yes":(sl.capped?"cap":"no"))<<":"<<sl.nodes;
   if(ok)for(int v=0;v<g.n;++v)std::cout<<' '<<sl.sol.val[v];
  }
  std::cout<<std::endl;
 }
}
