#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=array<uint16_t,17>;
struct Hash {
    size_t operator()(Key const& x) const {
        uint64_t h=0x342d4bca372;
        for(auto t:x) h=(h^(h>>23)^t)*0x9e3779b185ebca87ULL;
        return h;
    }
};

Key key(string line) {
    istringstream is(line);
    string tag;
    int n;
    is>>tag>>n;
    assert(tag=="TYPE"&&2<=n&&n<=4);
    vector<array<int,3>> groups(n);
    int used=0;
    for(auto &g:groups)
        for(int &x:g) { is>>x; if(x>=0) { assert(!(used>>x&1));used|=1<<x; } }
    array<pair<int,int>,17> edges{};
    array<uint16_t,18> mark{};
    for(int i=0;i<9;i++) is>>edges[i].first>>edges[i].second;
    Key K{};
    for(auto &x:K) is>>x;
    assert(is); is>>ws; assert(is.eof());
    int nt=0;
    for(int i=0;i<10;i++) if(!(used>>i&1)) mark[nt++]=1<<i;
    assert(nt+n==6);
    int v=10,e=9;
    for(int i=0;i<n;i++) {
        auto [a,b,c]=groups[i];
        int u=nt+i;
        if(c<0) {
            edges[e++]={u,v};edges[e++]={u,v+1};
            mark[v++]=1<<a;mark[v++]=1<<b;
        } else {
            edges[e++]={v,v+1};edges[e++]={v,v+2};
            edges[e++]={u,v};edges[e++]={u,v+3};
            mark[v+1]=1<<a;mark[v+2]=1<<b;mark[v+3]=1<<c;
            v+=4;
        }
    }
    assert(v==18&&e==17);
    vector<int> G[18];
    for(auto [a,b]:edges) {G[a].push_back(b);G[b].push_back(a);}
    auto visit=[&](auto self,int a,int p)->int{
        int m=mark[a];
        for(int b:G[a]) if(b!=p) m|=self(self,b,a);
        return m;
    };
    for(int i=0;i<17;i++) {
        auto [a,b]=edges[i];
        auto m=visit(visit,a,b);assert(m>0&&m<1023);
        K[i]|=(min(m,1023^m)<<2);
    }
    sort(K.begin(),K.end());
    return K;
}

struct Shape {
    vector<int> stabilizer;
    unordered_map<Key,string,Hash> types;
};
struct Canon {
    int id;
    vector<int> maps;
};
using Act=vector<array<uint16_t,1024>>;

Key untyped(Key K) { for(auto &x:K) x&=~3;return K; }
Key apply(Act const &A,int p,Key const &K) {
    Key L{};
    for(int i=0;i<17;i++) L[i]=A[p][K[i]>>2]|(K[i]&3);
    sort(L.begin(),L.end());
    return L;
}
Key canon(Act const &A,vector<int> const &P,Key const &K){
    assert(!P.empty());
    Key C=apply(A,P[0],K);
    for(size_t i=1;i<P.size();i++) C=min(C,apply(A,P[i],K));
    return C;
}

int main(int argc,char **argv){
    assert(argc==3);
    ifstream M(argv[1]);
    Act act;
    for(array<int,10> p;M>>p[0];) {
        for(int j=1;j<10;j++) M>>p[j];
        array<uint16_t,1024> P{};
        for(int m=0;m<1024;m++){
            int n=0;
            for(int j=0;j<10;j++) if(m>>j&1) n|=1<<p[j];
            P[m]=min(n,n^1023)<<2;
        }
        act.push_back(P);
    }
    unordered_map<Key,Canon,Hash> memo;
    unordered_map<Key,int,Hash> Itype;
    vector<Shape> D;
    int rows=0;
    for(string s;getline(cin,s);){
        Key K=key(s), U=untyped(K);
        if(!memo.contains(U)){
            vector<int> A;
            Key C=U;
            for(int p=0;p<act.size();p++){
                Key V=apply(act,p,U);
                if(V<C){A.clear();C=V;}
                if(V==C)A.push_back(p);
            }
            auto [it,newshape]=Itype.try_emplace(C,D.size());
            if(newshape){
                vector<int> S;
                for(int p=0;p<act.size();p++)if(apply(act,p,C)==C)S.push_back(p);
                D.push_back({move(S),{}});
            }
            assert(D[it->second].stabilizer.size()==A.size());
            memo.emplace(U,Canon{it->second,move(A)});
        }
        auto const &c=memo.at(U);
        D[c.id].types.try_emplace(canon(act,c.maps,K),s);
        ++rows;
    }
    int total=0,maxima=0;
    vector<Key> exact, quotientMaxima;
    int results[18][18]{};
    for(auto const &S:D){
        total+=S.types.size();
        for(auto const& [K,s]:S.types){
            exact.push_back(K);
            bool peak=true;
            for(int i=0;i<17;i++)if((K[i]&3)!=2){
                Key L=K;
                L[i]=(K[i]&~3)|2;
                if(S.types.contains(canon(act,S.stabilizer,L))){peak=false;break;}
            }
            if(peak){
                int W=0, O=0;
                for(auto c:K){W+=(c&3)==2;O+=(c&3)==1;}
                results[O][W]++;
                maxima++;
                quotientMaxima.push_back(K);
                cout<<s<<'\n';
            }
        }
    }
    auto write=[&](auto &keys, string path) {
        sort(keys.begin(),keys.end());
        ofstream out(path);
        for(auto &K:keys){
            for(auto x:K)out<<x<<' ';
            out<<'\n';
        }
    };
    write(exact,argv[2]);
    write(quotientMaxima,string(argv[2])+".max");
    cerr<<"rows "<<rows<<" input untyped "<<memo.size()<<" abstract untyped "<<D.size()
        <<" abstract typed "<<total<<" maximal typed "<<maxima<<'\n';
    for(int a=0;a<18;a++) for(int b=0;b<18;b++) if(results[a][b])cerr<<a<<' '<<b<<' '<<results[a][b]<<'\n';
}
