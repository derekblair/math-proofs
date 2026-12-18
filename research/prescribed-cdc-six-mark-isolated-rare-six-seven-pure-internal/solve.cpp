#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <unordered_set>
using namespace std;
using P=array<int,10>;
using Word=uint32_t;
using Edge=pair<int,int>;
array<uint8_t,1<<20> rank_good;
vector<Edge> ord;
vector<P> action[10];
vector<P> labels;
ofstream exact_data;
array<array<int,3>,6> permutations3;
struct L{int u,v,rare,pu,pv;};
struct Shape{
    array<L,7> E;
    array<int,10> Pn,Port;
    vector<P> aut;
    array<vector<Word>,8> core;
};

void init(){
    for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)ord.emplace_back(a,b);
    array<int,5> p={0,1,2,3,4};
    do{
        P Q{};
        for(int i=0;i<10;i++){
            auto [a,b]=ord[i];
            Edge e=minmax(p[a],p[b]);
            Q[i]=find(ord.begin(),ord.end(),e)-ord.begin();
        }
        int i=find(Q.begin(),Q.end(),0)-Q.begin();
        action[i].push_back(Q);
    }while(next_permutation(p.begin(),p.end()));
    for(auto&q:action)assert(q.size()==12);
    array<int,3> h{1,2,3};int i=0;
    do{permutations3[i++]=h;}while(next_permutation(h.begin(),h.end()));
    P A{0,1,2,3,4,5,6,7,8,9};
    do{
        bool good=true;
        for(auto &q:action[0]){
            P B{};
            for(int j=0;j<10;j++)B[j]=q[A[j]];
            if(B<A){good=false;break;}
        }
        if(good)labels.push_back(A);
    }while(next_permutation(A.begin()+1,A.end()));
    assert(labels.size()==30240);
    for(int t=0;t<59049;t++){
        int q=t,r=0;Word w=0;
        array<int,8>B{};
#ifdef AUDIT
        array<bool,256>S{};S[0]=true;
#endif
        for(int j=0;j<10;j++){
            int h=q%3+1;q/=3;w|=Word(h)<<(2*j);
            auto [a,b]=ord[j];
            int x=((h<<(2*a))^(h<<(2*b)))&255;
#ifndef AUDIT
            while(x){
                int k=bit_width(unsigned(x))-1;
                if(B[k]) x^=B[k];else{B[k]=x;r++;break;}
            }
#else
            auto old=S;
            for(int k=0;k<256;k++)if(old[k]) S[k^x]=true;
#endif
        }
#ifdef AUDIT
        r=all_of(S.begin(),S.end(),[](int x){return x;})?8:0;
#endif
        rank_good[w]=(r==8);
    }
}

uint64_t enc(P const&A){
    uint64_t w=0;
    for(int a:A)w=(w<<4)|a;
    return w;
}
P canon(P const &A){
    P best{};best.fill(10);
    for(auto &q:action[A[0]]){
        P B{};
        for(int j=0;j<10;j++)B[j]=q[A[j]];
        best=min(best,B);
    }
    return best;
}
vector<P> choices(Shape const&S){
    unordered_set<uint64_t> have;
    vector<P> C;
    for(auto&x:labels){
        if(have.contains(enc(x)))continue;
        C.push_back(x);
        for(auto&p:S.aut){
            P y{};
            for(int j=0;j<10;j++)y[p[j]]=x[j];
            have.insert(enc(canon(y)));
        }
    }
    assert(have.size()==labels.size());
    return C;
}

void prepare(Shape&S){
    array<int,8> d{};
    for(auto &e:S.E){e.pu=d[e.u]++;e.pv=d[e.v]++;}
    for(int j=0;j<10;j++)S.Port[j]=d[S.Pn[j]]++;
    assert(all_of(d.begin(),d.end(),[](int h){return h==3;}));
    array<array<int,3>,8> A{};
#ifndef AUDIT
    auto rec=[&](auto const&self,int i)->void{
        if(i<8){
            for(auto h:permutations3){A[i]=h;self(self,i+1);}
            return;
        }
        int rare=0,f=0,j=0;
        for(auto e:S.E){
            int p=A[e.u][e.pu],q=A[e.v][e.pv];
            if(e.rare){if(p==q)return;rare^=p^q;}
            else f|=int(p!=q)<<j++;
        }
        if(rare)return;
        Word w=0;
        for(int k=0;k<10;k++)w|=Word(A[S.Pn[k]][S.Port[k]])<<(2*k);
        S.core[f].push_back(w);
    };
    A[0]=permutations3[0];rec(rec,1);
#else
    // Independent actual edge-constraint traversal of the junction tree.
    // Each short shaft is expanded directly by enforcing different endpoint hues.
    vector<pair<int,int>> adj[8];
    vector<int> type(7);
    int j=0;
    for(int i=0;i<7;i++){
        auto e=S.E[i];adj[e.u].push_back({e.v,i});adj[e.v].push_back({e.u,i});
        type[i]=e.rare?-1:j++;
    }
    vector<array<int,4>> order={array<int,4>{0,-1,-1,-1}};
    for(size_t k=0;k<order.size();k++){
        auto [v,p,b,c]=order[k];
        for(auto[w,i]:adj[v])if(w!=p)order.push_back({w,v,i,int(k)});
    }
    for(int bits=0;bits<(1<<j);bits++){
        auto rec=[&](auto const&self,int i,int sum)->void{
            if(i==8){
                if(sum)return;
                Word w=0;for(int j=0;j<10;j++)w|=Word(A[S.Pn[j]][S.Port[j]])<<(2*j);
                S.core[bits].push_back(w);return;
            }
            auto [v,p,which,k]=order[i];
            auto e=S.E[which];
            int x=e.u==v?e.pu:e.pv;
            int y=e.u==v?e.pv:e.pu;
            int old=A[p][y];
            bool flag=type[which]<0||((bits>>type[which])&1);
            for(auto h:permutations3)if((old!=h[x])==flag){
                A[v]=h;self(self,i+1,sum^(type[which]<0?(old^h[x]):0));
            }
        };
        A[0]=permutations3[0];
        rec(rec,1,0);
    }
#endif
    int n=1<<(7-count_if(S.E.begin(),S.E.end(),[](auto e){return e.rare;}));
    for(int j=0;j<n;j++){
        auto &D=S.core[j];
        sort(D.begin(),D.end());D.erase(unique(D.begin(),D.end()),D.end());
        if(D.empty())cout<<"EMPTY cohort "<<j<<endl;
    }
}
uint64_t rnd(uint64_t &x){x^=x>>12;x^=x<<25;x^=x>>27;return x*2685821657736338717ULL;}
vector<Word> sample(vector<Word> const&C,int F,int n){
    vector<Word> Z;uint64_t seed=0x1124B27F231AB234ULL+(F<<1);
#ifdef AUDIT
    seed=0xa5c21e98db7cc631ULL+(F<<3);
#endif
    for(int i=0;i<n;i++){
        Word w=C[rnd(seed)%C.size()],z=w;
        unsigned m=F;
        while(m){
            int j=countr_zero(m);m&=m-1;
            int h=(w>>(2*j))&3;
            int q=(h+(rnd(seed)&1))%3+1;
            z^=Word(h^q)<<(2*j);
        }
        Z.push_back(z);
    }
    return Z;
}
bool exhaustive(vector<Word> const&C,int F,P const&p,
                array<Word,1024> const&LO,array<Word,1024> const&HI){
    for(Word w:C){
        auto seek=[&](auto const&self,Word z,unsigned left)->bool{
            if(!left)return rank_good[LO[z&1023]|HI[z>>10]];
            int j=countr_zero(left);left&=left-1;
            int h=(w>>(2*j))&3;
            for(int q=1;q<=3;q++)if(q!=h)
                if(self(self,z^(Word(h^q)<<(2*j)),left))return true;
            return false;
        };
        if(seek(seek,w,F))return true;
    }
    return false;
}

void finish(Shape&S,int id){
    prepare(S);
    auto L=choices(S);
    int n=1<<(7-count_if(S.E.begin(),S.E.end(),[](auto e){return e.rare;}));
    cout<<"shape "<<id<<" label-orbits "<<L.size()<<" core cohorts";
    for(int i=0;i<n;i++)cout<<" "<<S.core[i].size();
    cout<<endl;
    if(exact_data.is_open()){
        exact_data<<"shape "<<id<<" label orbits "<<L.size()<<'\n';
        for(auto &p:L){for(int x:p)exact_data<<x<<' ';exact_data<<'\n';}
        for(int i=0;i<n;i++){auto &D=S.core[i];exact_data<<"cohort "<<D.size()<<'\n';for(auto w:D)exact_data<<w<<' ';exact_data<<'\n';}
    }
    constexpr int N=24;
    array<array<array<Word,N>,1024>,8> tests{};
    for(int b=0;b<n;b++)for(int f=0;f<1024;f++){
        if(S.core[b].empty())continue;
        auto Z=sample(S.core[b],f,N);
        copy(Z.begin(),Z.end(),tests[b][f].begin());
    }
    uint64_t exact=0,failed=0,total=0;
    for(size_t j=0;j<L.size();j++){
        auto const&p=L[j];
        array<Word,1024> LO{},HI{};
        for(Word w=0;w<1024;w++)
            for(int u=0;u<5;u++){
                LO[w]|=((w>>(2*u))&3)<<(2*p[u]);
                HI[w]|=((w>>(2*u))&3)<<(2*p[u+5]);
            }
        for(int b=0;b<n;b++)for(int f=0;f<1024;f++){
            ++total;
            if(S.core[b].empty()){++failed;continue;}
            bool ok=false;
            for(Word z:tests[b][f]){
                if(rank_good[LO[z&1023]|HI[z>>10]]){ok=true;break;}
            }
            if(!ok){
                ++exact;
                if(!exhaustive(S.core[b],f,p,LO,HI)){
                    ++failed;
                    cout<<"FAIL "<<id<<" "<<b<<" "<<f<<" "<<j;
                    for(int u:p)cout<<" "<<u;
                    cout<<endl;
                }
            }
        }
    }
    cout<<"final "<<id<<" total "<<total<<" exact fallback "<<exact<<" fail "<<failed<<endl;
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    if(argc==3)exact_data.open(argv[2]);
    init();
    cout<<"ordinary rank-good palette words "<<count(rank_good.begin(),rank_good.end(),1)<<endl;
    if(exact_data.is_open()){
        for(Word w=0;w<rank_good.size();w++)if(rank_good[w])exact_data<<w<<' ';
        exact_data<<'\n';
    }
    ifstream f(argv[1]);
    int n; f>>n;assert(n>0);
    for(int i=0;i<n;i++){
        Shape S;
        for(auto &e:S.E)f>>e.u>>e.v>>e.rare;
        assert(count_if(S.E.begin(),S.E.end(),[](auto e){return e.rare;})>=4);
        for(int &v:S.Pn)f>>v;
        int k;f>>k;S.aut.resize(k);
        for(auto&p:S.aut)for(int &v:p)f>>v;
        assert(f);
        finish(S,i);
    }
}
