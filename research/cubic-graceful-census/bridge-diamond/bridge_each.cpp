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
#include <vector>

using Mask=uint64_t;
constexpr int maxn=22;
constexpr int maxm=33;
constexpr Mask bit(int z){return Mask(1)<<z;}
struct Graph {
    int n=0,m=0;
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
            if(c&bit(d)) return false;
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
                if(c&b){ok=false;break;}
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
            for(auto [a,b]:g.es) if(s.val[a]<0||s.val[b]<0){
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
            for(auto [a,b]:g.es) if(s.val[a]<0||s.val[b]<0)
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
    bool run(int first,int second){
        // Use the 0,m edge and complement symmetry.
        for(auto [a,b]:g.es) {
            if(a!=first||b!=second)continue; Mask reach=bit(a); for(int i=0;i<g.n;++i)for(auto [x,y]:g.es)if(x!=a||y!=b)if(reach&(bit(x)|bit(y)))reach|=bit(x)|bit(y); if(reach&bit(b))continue; State s; assert(s.place(g,a,0)&&s.place(g,b,g.m));
            if(go(s))return true;
            if(capped)return false;
        }
        return false;
    }
};
int main(int argc,char**argv) {
    uint64_t limit=argc>1?std::stoull(argv[1]):1000000;
    uint64_t n=0,solved=0,nodes=0,maxnodes=0;
    std::string line;
    while(std::getline(std::cin,line)){
        if(line.empty())continue;
        auto space=line.find(' '); std::string g6=line.substr(0,space); int a,b; std::istringstream(line.substr(space))>>a>>b; Graph g(g6); Solver s(g,limit);
        bool ok=s.run(a,b); ++n; nodes+=s.nodes; maxnodes=std::max(maxnodes,s.nodes);
        if(!ok){ std::cout<<line<<" ? "<<s.nodes<<" "<<(s.capped?"cap":"exhausted")<<'\n'; }
        else {
            ++solved; std::cout<<line;
            for(int i=0;i<g.n;++i)std::cout<<' '<<s.sol.val[i];
            std::cout<<'\n';
        }
    }
    std::cerr<<"input="<<n<<" positive="<<solved<<" nodes="<<nodes<<" max_nodes="<<maxnodes<<'\n';
}
