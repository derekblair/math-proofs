#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
#include <utility>
static std::vector<std::vector<std::pair<int,int>>> graph;
static std::vector<uint8_t> mark;
static std::array<int,5> allowed;
static int terminal;
static bool dyadic(int x) { return x>=4 && (x&(x-1))==0; }
static bool seek(int u,int v,int len,int extra) {
    if(u==v) {
        if(extra>=0) return dyadic(len+extra);
        return std::find(allowed.begin(),allowed.end(),len)==allowed.end();
    }
    mark[u]=1;
    for(auto [w,weight]:graph[u]) {
        if(!mark[w] && seek(w,v,len+weight,extra)) {
            mark[u]=0;
            return true;
        }
    }
    mark[u]=0;
    return false;
}
extern "C" {
void pc_init(int n,int t,int a,int b,int c,int d,int e) {
    graph.assign(n,{});
    mark.assign(n,0);
    terminal=t;
    allowed={a,b,c,d,e};
}
void pc_add(int u,int v,int w) {
    graph[u].emplace_back(v,w);
    graph[v].emplace_back(u,w);
}
void pc_remove(int u,int v) {
    for(auto [x,y]:{std::pair{u,v},std::pair{v,u}}) {
        auto &E=graph[x];
        auto it=std::find_if(E.begin(),E.end(),[=](auto p){return p.first==y;});
        assert(it!=E.end());
        E.erase(it);
    }
}
bool pc_cycle(int u,int v,int w) {return seek(u,v,0,w);}
bool pc_portal() {return seek(0,terminal,0,-1);}
}
