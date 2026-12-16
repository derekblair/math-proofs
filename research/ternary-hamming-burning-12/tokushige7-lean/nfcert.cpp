// Usage: nfcert accepted_order.txt nfcerts.tsv
// For every normal-form profile (n0 = max, lex tie-break), in the Lean walk order, find a
// coalesced certificate: blocks (type masks) partitioning the occupied types, a phase per block,
// sorted block sizes equal to an accepted shape (index in acceptedShapes7), and the
// first-three-band check with the bounds sum_s (M_s + N_s - p) <= agree <= sum_s min(M_s, N_s).
#include <bits/stdc++.h>
using namespace std;
using P=array<int,9>;
map<vector<int>,int> accIdx;
int Mo(int x){return ((x%3)+3)%3;}
P prof; vector<int> occ;
struct Blk{int mask;int n;};
bool phaseCheck(vector<Blk> const&bl, vector<int>&phases){
  int B=bl.size();
  static int lo[10][3][9], hi[10][3][9];
  for(int b=0;b<B;b++){
    int n=bl[b].n;
    for(int ph=0;ph<3;ph++){
      int M[3]; for(int d=0;d<3;d++) M[d]=n/3+(Mo(d-ph)<n%3);
      for(int c=0;c<3;c++)for(int e=0;e<3;e++){
        int N[3]={0,0,0};
        for(int t=0;t<9;t++) if(bl[b].mask>>t&1){ int sig = c==0?0:(c==1?t/3:t%3); N[Mo(sig+e)]+=prof[t]; }
        int l=0,h=0; for(int s=0;s<3;s++){ l+=max(0,M[s]+N[s]-n); h+=min(M[s],N[s]); }
        lo[b][ph][3*c+e]=l; hi[b][ph][3*c+e]=h;
      }
    }
  }
  int nph[10]; for(int b=0;b<B;b++) nph[b]= (bl[b].n%3==0)?1:3;
  vector<int> ph(B,0);
  while(true){
    bool ok=true;
    for(int j=0;j<9&&ok;j++){
      int L=0,H=0; for(int b=0;b<B;b++){L+=lo[b][ph[b]][j];H+=hi[b][ph[b]][j];}
      int c=j/3; if(L<7-c||H>8+c) ok=false;
    }
    if(ok){phases=ph;return true;}
    int b=0; while(b<B){ ph[b]++; if(ph[b]<nph[b]) break; ph[b]=0; b++; }
    if(b==B) return false;
  }
}
bool solved; vector<Blk> bestBl; vector<int> bestPh; int bestCost; int bestIdx;
void consider(vector<Blk> bl){
  vector<int> sz; for(auto&b:bl) sz.push_back(b.n); sort(sz.begin(),sz.end());
  auto it=accIdx.find(sz); if(it==accIdx.end()) return;
  int cost=0; for(auto&b:bl){int c=__builtin_popcount(b.mask); if(c>1) cost+=b.n*10+c;}
  if(solved && cost>=bestCost) return;
  vector<int> phases;
  if(phaseCheck(bl,phases)){ solved=true; bestCost=cost; bestBl=bl; bestPh=phases; bestIdx=it->second; }
}
void rec(int i, vector<int>& blkOf, int nbk){
  if(i==(int)occ.size()){
    vector<Blk> bl(nbk,{0,0});
    for(int k=0;k<(int)occ.size();k++){ bl[blkOf[k]].mask|=1<<occ[k]; bl[blkOf[k]].n+=prof[occ[k]]; }
    consider(bl); return;
  }
  for(int b=0;b<nbk;b++){ blkOf[i]=b; rec(i+1,blkOf,nbk); }
  blkOf[i]=nbk; rec(i+1,blkOf,nbk+1);
}
int main(int argc,char**argv){
  if(argc!=3){fprintf(stderr,"usage: nfcert accepted_order.txt nfcerts.tsv\n");return 2;}
  { ifstream in(argv[1]); string l; int i=0; while(getline(in,l)){ istringstream s(l); string w; vector<int>a; while(getline(s,w,',')) a.push_back(stoi(w)); accIdx[a]=i++; } }
  fprintf(stderr,"accepted %zu\n",accIdx.size());
  FILE* out=fopen(argv[2],"w");
  long long nNF=0,nId=0,nCoal=0,nRes=0;
  P p{};
  for(int n0=3;n0<=22;n0++){
    p[0]=n0;
    function<void(int,int)> walk=[&](int i,int s){
      if(i==9){ if(s!=0) return;
        array<int,4> A={p[1],p[3],p[4],p[5]}, B={p[2],p[6],p[8],p[7]};
        if(A<B) return;
        nNF++;
        prof=p; occ.clear(); for(int t=0;t<9;t++) if(p[t]) occ.push_back(t);
        solved=false; bestCost=1<<30;
        // identity first
        { vector<Blk> bl; for(int t:occ) bl.push_back({1<<t,p[t]}); consider(bl); }
        bool ident=solved;
        if(!solved){ vector<int> blkOf(occ.size(),0); rec(1,blkOf,1); }
        for(int t=0;t<9;t++) fprintf(out,"%d%c",p[t],t<8?',':'\t');
        if(!solved){ nRes++; fprintf(out,"RES\n"); return; }
        if(ident) nId++; else nCoal++;
        fprintf(out,"%d\t",bestIdx);
        for(size_t b=0;b<bestBl.size();b++) fprintf(out,"%s%d:%d",b?"|":"",bestBl[b].mask,bestPh[b]);
        fprintf(out,"\n");
        return; }
      for(int x=0;x<=min(s,n0);x++){ p[i]=x; walk(i+1,s-x); }
    };
    walk(1,22-n0);
  }
  fclose(out);
  printf("NF %lld identity %lld coalesced %lld residual %lld\n",nNF,nId,nCoal,nRes);
}
