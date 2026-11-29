#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using L=array<unsigned char,4>;
using Z=__uint128_t;
using U=uint64_t;
static L factor[5][6][9];
static int tags[40], pos[5][40];
static U calls=0,hits=0;

int low(Z x){U z=U(x);return z?countr_zero(z):64+countr_zero(U(x>>64));}
int count(Z x){return popcount(U(x))+popcount(U(x>>64));}
Z bit(int j){return Z(1)<<j;}
struct TT {
 int role;
 unsigned mask;
};
struct Gate {
 int p,q;
 array<int,3> outside;
 array<int,40> idx;
 vector<TT> small[5][6]; // static relevant candidate triples
 vector<TT> base;       // one exterior
 array<int8_t,216> cache{};
 struct Key {
  array<unsigned,81> data;
  bool operator==(const Key& o)const{return data==o.data;}
 };
 struct Hash {
  size_t operator()(const Key& k)const{
   U v=15441;
   for(unsigned z:k.data) v=(v^z)*11995408973635179863ULL;
   return v;
  }
 };
 unordered_map<Key,bool,Hash> cross_cache;
 Gate(){}
 Gate(int plane,int partner):p(plane),q(partner){
  int i=0,j=0;
  for(int s=0;s<5;s++)if(s!=p&&s!=q)outside[j++]=s;
  for(int x=0;x<40;x++){
   bool active=(tags[x]>>p&1) && !(tags[x]>>q&1);
   idx[x]=active?i++:-1;
  }
  assert(i==9);
  for(int s:outside)for(int k=0;k<6;k++)for(L l:factor[s][k])emit(small[s][k],l);
 }
 void emit(vector<TT>& A,L line){
  int c=-1,g=0;unsigned mask=0;
  for(int x:line)if(tags[x]>>p&1){c=x;g++;}
   else mask|=1u<<pos[p][x];
  if(g==1&&idx[c]>=0)A.push_back({idx[c],mask});
 }
 void reset(const array<L,85>& X){
  base.clear(); cache.fill(-1);
  for(const L& x:X)emit(base,x);
 }
 bool solve(const Key& K)const{
  array<Z,36> items{};
  array<U,81> mask{};
  for(int i=0;i<81;i++){
   mask[i]=(U(1)<<(27+i/9))|K.data[i];
   for(U x=mask[i];x;x&=x-1)items[countr_zero(x)]|=bit(i);
  }
  array<Z,81> coexist{};
  for(int i=0;i<81;i++){
   Z conflicts=0;
   for(U x=mask[i];x;x&=x-1)conflicts|=items[countr_zero(x)];
   coexist[i]=~conflicts;
  }
  array<vector<Z>,81> rows;
  auto classes=[&](auto&& self,U rem,Z avail,Z used)->void{
   if(!rem){for(Z x=used;x;x&=x-1)rows[low(x)].push_back(used);return;}
   int limit=10;Z best=0;
   for(U x=rem;x;x&=x-1){
    Z s=avail&items[countr_zero(x)];int n=count(s);
    if(!n)return;
    if(n<limit){limit=n;best=s;if(n==1)break;}
   }
   for(Z x=best;x;x&=x-1){
    int i=low(x);
    self(self,rem^mask[i],avail&coexist[i],used|bit(i));
   }
  };
  classes(classes,(U(1)<<36)-1,bit(81)-1,0);
  auto cover=[&](auto&& self,Z rem)->bool{
   if(!rem)return true;
   int limit=100000000;
   vector<Z> best,v;
   for(Z z=rem;z;z&=z-1){
    v.clear();
    for(Z w:rows[low(z)])if((w&rem)==w){
     v.push_back(w);if((int)v.size()>=limit)break;
    }
    if(v.empty())return false;
    if((int)v.size()<limit){limit=v.size();best.swap(v);if(limit==1)break;}
   }
   for(Z c:best)if(self(self,rem^c))return true;
   return false;
  };
  return cover(cover,bit(81)-1);
 }
 bool test(const array<int,5>& a){
  int i=0;
  for(int s:outside){assert(a[s]>=0);i=6*i+a[s];}
  if(cache[i]>=0){hits++;return cache[i];}
  Key K;array<int,9> curs{};
  auto push=[&](const vector<TT>& data){
   for(auto x:data){int t=curs[x.role]++;assert(t<9);K.data[9*x.role+t]=x.mask;}
  };
  push(base);
  for(int s:outside)push(small[s][a[s]]);
  for(int j=0;j<9;j++){
   assert(curs[j]==9);
   sort(K.data.begin()+9*j,K.data.begin()+9*j+9);
  }
  auto found=cross_cache.find(K);
  if(found!=cross_cache.end()){hits++;return cache[i]=found->second;}
  ++calls;
  bool yes=solve(K);
  if(cross_cache.size()>=15500)cross_cache.clear();
  cross_cache.emplace(K,yes);
  return cache[i]=yes;
 }
};
int main(int argc,char**argv){
 assert(argc>=3);
 ifstream tpl(string(argv[1])+"/templates.bin",ios::binary);
 for(int&x:tags)x=tpl.get();
 for(auto& a:factor)for(auto& b:a)for(L& l:b)tpl.read((char*)l.data(),4);
 assert(tpl);
 for(int p=0;p<5;p++){
  int j=0;
  for(int x=0;x<40;x++)pos[p][x]=(tags[x]>>p&1)?-1:j++;
  assert(j==27);
 }
 array<array<Gate,5>,5> G;
 for(int p=0;p<5;p++)for(int q=0;q<5;q++)if(p!=q)G[p][q]=Gate(p,q);
 string input=argv[2];ifstream f(string(argv[1])+"/"+input+".bin",ios::binary);
 ifstream ids(string(argv[1])+"/"+input+".txt");
 assert(f&&ids);
 cout<<"CHART "<<input<<" q zero="<<ids.rdbuf();
 int start=argc>3?stoi(argv[3]):0;
 int stop=argc>4?stoi(argv[4]):999999;
 f.seekg(340LL*start);
 unsigned long long count=0,pass[5]={};
 array<L,85> base;
 array<int,5>a; a.fill(-1);
 array<int,5> order={2,3,4,1,0}; // at depth three immediately constrain pair (0,1)
 vector<pair<int,int>> tests[5];
 for(int p=0;p<5;p++)for(int q=p+1;q<5;q++){
  int h=4;
  while(order[h]==p||order[h]==q)h--;
  tests[h].push_back({p,q});
 }
 auto dfs=[&](auto&& self,int d)->void{
  if(d==5){count++;cout<<"PASS_MATCHED exterior "<<start<<" internal ";
   for(int x:a)cout<<x<<' ';cout<<endl;return;}
  for(int x=0;x<6;x++){
   a[order[d]]=x;
   bool ok=true;
   for(auto [p,q]:tests[d])if(!G[p][q].test(a)||!G[q][p].test(a)){ok=false;break;}
   if(ok){pass[d]++;self(self,d+1);}
  }
  a[order[d]]=-1;
 };
 int original=start;
 for(;start<stop&&f.read((char*)base.data(),340);start++){
  for(int p=0;p<5;p++)for(int q=0;q<5;q++)if(p!=q)G[p][q].reset(base);
  dfs(dfs,0);
  if((start+1)%200==0)cerr<<"checkpoint "<<input<<' '<<start+1<<" tests "<<calls<<" hits "<<hits<<" accepted "<<count<<endl;
 }
 cout<<"RESULT "<<input<<" start "<<original<<" stop "<<start<<" gates "<<calls<<" cached "<<hits<<" survivors "<<count<<" prefix";
 for(U v:pass)cout<<' '<<v;
 cout<<endl;
}
