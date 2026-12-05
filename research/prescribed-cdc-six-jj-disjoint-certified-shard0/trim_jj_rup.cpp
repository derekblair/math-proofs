#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Step{int id;vector<int> concl,hints;};
struct BReader{
 ifstream is;
 BReader(char const*s):is(s,ios::binary){}
 int byte(){return is.get();}
 int num(){
  uint64_t v=0;int s=0,c;
  do{
   c=byte();
   if(c<0||s>28)throw runtime_error("bad varint");
   v|=uint64_t(c&127)<<s;s+=7;
  }while(c&128);
  if(v>uint32_t(INT32_MAX)*2u+1u)throw runtime_error("oversize");
  int x=v>>1;return (v&1)?-x:x;
 }
 vector<int> seq(){vector<int>r;for(int x;(x=num());)r.push_back(x);return r;}
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 ifstream f(argv[1]);string p,cnf;int V,N;
 if(!(f>>p>>cnf>>V>>N)||p!="p"||cnf!="cnf"||V<=0||N<=0)throw runtime_error("header");
 BReader in(argv[2]);vector<Step>ss;int last=N,empty=0;uint64_t del=0,hints=0;
 for(int c;(c=in.byte())>=0;){
  if(c=='d'){++del;for(int j:in.seq())if(j<=0||j>last)throw runtime_error("bad deletion");continue;}
  if(c!='a')throw runtime_error("unknown action");
  int q=in.num();
  if(q<=last)throw runtime_error("nonincreasing clause");
  auto a=in.seq(),h=in.seq();hints+=h.size();
  for(int n:h)if(n<=0||n>=q)throw runtime_error("not strictly earlier pure RUP hint");
  for(int a:a)if(abs(a)>V)throw runtime_error("out-of-domain literal");
  if(a.empty()){
   if(empty)throw runtime_error("repeated empty");
   empty=q;
  }
  ss.push_back({q,move(a),move(h)});last=q;
 }
 if(!empty)throw runtime_error("no contradiction");
 vector<int>idx(last+1,-1),arc(last+1),remap(last+1);
 for(int i=0;i<ss.size();i++)idx[ss[i].id]=i;
 vector<int> todo{empty};
 size_t sec=0,ini=0;
 while(!todo.empty()){
  int q=todo.back();todo.pop_back();if(arc[q])continue;
  arc[q]=1;
  if(q<=N){++ini;continue;}
  if(idx[q]<0)throw runtime_error("missing learned clause");
  ++sec;
  for(int h:ss[idx[q]].hints)todo.push_back(h);
 }
 vector<vector<int>> cert(1);
 ofstream of(argv[3]),out(argv[4]);
 of<<"p cnf "<<V<<" "<<ini<<"\n";
 for(int i=1;i<=N;i++){
  vector<int> vals;
  for(int x;;){
   if(!(f>>x)||abs(x)>V)throw runtime_error("bad DIMACS literal");
   if(x==0)break;
   if(arc[i])vals.push_back(x);
  }
  if(arc[i]){
   remap[i]=cert.size();
   for(int x:vals)of<<x<<" ";of<<"0\n";
   cert.push_back(move(vals));
  }
 }
 string extra;if(f>>extra)throw runtime_error("trailing data");
 vector<int> as(V+1);
 int checked=0;uint64_t units=0;
 for(auto const&s:ss){
  if(!arc[s.id])continue;
  const int stamp=++checked;
  bool conflicted=false;
  auto set=[&](int z){
   int a=abs(z);
   if(as[a]==(z<0?stamp:-stamp))conflicted=true;
   as[a]=(z<0?-stamp:stamp);
  };
  for(int v:s.concl)set(-v);
  for(int h:s.hints){
   if(conflicted)break;
   if(!remap[h])throw runtime_error("no mapped dependency");
   int pending=0,undecided=0;bool sat=false;
   for(int x:cert[remap[h]]){
    int b=as[abs(x)];
    if(abs(b)!=stamp){pending=x;++undecided;}
    else if((b>0)==(x>0)){sat=true;break;}
   }
   if(sat||undecided>1)throw runtime_error("invalid RUP hint order");
   if(undecided==0)conflicted=true;
   else{set(pending);++units;}
  }
  if(!conflicted)throw runtime_error("no RUP conflict");
  remap[s.id]=cert.size();out<<cert.size()<<" ";
  for(int x:s.concl)out<<x<<" ";out<<"0 ";
  for(int x:s.hints)out<<remap[x]<<" ";
  out<<"0\n";
  cert.push_back(s.concl);
 }
 cout<<"pure-RUP checked full anchor "<<V<<" "<<N<<" "<<ss.size()<<" "<<hints<<" "<<del
     <<"; trimmed "<<ini<<" input clauses "<<sec<<" learnt "<<units<<" units and empty\n";
}
