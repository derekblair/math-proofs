#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using Q=std::array<int,9>;
struct Lab { std::array<unsigned char,9> r,c; };
struct Block {int mask,n,lo,rem;};
struct Plan {std::vector<Block> bs; int r;};
std::set<Q> known, safe, sample;
std::vector<Lab> labelings;
const long long factorial[]={1,1,2,6,24,120,720,5040,40320,362880};
long long multiplicity(Q q){
  long long f=1;
  for(int i=0,j;i<9;i=j){
    j=i+1;while(j<9&&q[j]==q[i])++j;
    f*=factorial[j-i];
  }
  return f;
}
void makeplans(const Q &q, const std::vector<Block> &bs, int i, int used, int lower, int r, std::vector<Block> &picked, std::vector<Plan>&out){
  if(!picked.empty()){
    Q s{};int j=0;
    for(int k=0;k<9;++k)if(q[k]&&!(used>>k&1))s[j++]=q[k];
    for(auto &b:picked)s[j++]=b.n;
    std::sort(s.begin(),s.end());
    if(safe.count(s))out.push_back({picked,r});
  }
  for(int k=i;k<(int)bs.size();++k)if(!(bs[k].mask&used)&&lower+bs[k].lo<=3){
    auto b=bs[k];
    picked.push_back(b);makeplans(q,bs,k+1,used|b.mask,lower+b.lo,r-b.rem,picked,out);picked.pop_back();
  }
}
bool accepts(const Q&q,const Lab&l,const Plan&p){
  int dr=0,dc=0;
  for(auto &b:p.bs){
    int r[3]={},c[3]={};
    for(int m=b.mask;m;m&=m-1){
      int i=__builtin_ctz(static_cast<unsigned>(m));
      r[l.r[i]]+=q[i];c[l.c[i]]+=q[i];
    }
    dr+=b.n-*std::max_element(r,r+3);dc+=b.n-*std::max_element(c,c+3);
    if(dr>1 || dc>2) return false;
  }
  return dr==0 || dc<=1 || p.r!=4;
}
long long nsh=0,some=0,full=0,exact=0,plancount=0,tall=0;
void visit(Q q){
  ++nsh;auto mult=multiplicity(q);tall+=factorial[9]/mult;
  if(known.count(q) || !sample.count(q))return;
  int nz=0,remainder=0;
  for(int i=0;i<9;++i)if(q[i])nz|=1<<i,remainder+=q[i]%3;
  std::vector<Block> bs;
  for(int m=nz;m;m=(m-1)&nz){
    if(__builtin_popcount(static_cast<unsigned>(m))<2)continue;
    int s=0,max=0,t=0;
    for(int z=m;z;z&=z-1){
      int j=__builtin_ctz(static_cast<unsigned>(z));s+=q[j];max=std::max(max,q[j]);t+=q[j]%3;
    }
    if(s%3==0 && s-max<=3)bs.push_back({m,s,s-max,t});
  }
  std::vector<Block> now;
  std::vector<Plan> plans;
  makeplans(q,bs,0,0,0,remainder,now,plans);
  if(plans.empty())return;
  plancount+=plans.size();
  long long hits=0;
  for(auto &l:labelings){
    if(std::any_of(plans.begin(),plans.end(),[&](const Plan&p){
      int mm[2]={0,0};
      for(const auto &b:p.bs)for(int axis=0;axis<2;++axis){
        int loss=100;
        for(int label=0;label<3;++label){
          int d=0;
          for(int i=0;i<9;++i)if((b.mask&(1<<i))&&(axis==0?l.r[i]:l.c[i])!=label)d+=q[i];
          loss=std::min(loss,d);
        }
        mm[axis]+=loss;
      }
      return (mm[0]<=1&&mm[1]<=1) || (mm[0]==0&&mm[1]<=2) || (mm[0]<=1&&mm[1]<=2&&p.r!=4);
    }))++hits;
  }
  assert(hits%mult==0);
  if(hits){
    for(int a:q)if(a)std::cout<<a<<',';
    auto add=hits/mult;
    std::cout<<'\t'<<(hits/36)<<'\t'<<add<<'\t'<<factorial[9]/mult<<'\t'<<plans.size()<<'\n';
    ++some;exact+=add;full+=hits==(long long)labelings.size();
  }
}
void gen(Q &q,int k,int left,int lo){
  if(left==0){Q s=q;std::sort(s.begin(),s.end());visit(s);return;}
  if(k==9)return;
  for(int i=lo;i<=left;++i){q[k]=i;gen(q,k+1,left-i,i);q[k]=0;}
}
int main(){
  for(std::string line;std::getline(std::cin,line);){
    if(line.rfind("known ",0)!=0&&line.rfind("sample ",0)!=0)continue;
    std::istringstream in(line);std::string s;int tag;in>>s>>tag;
    Q q{};int i=0,x;while(in>>x){assert(i<9);q[i++]=x;}
    std::sort(q.begin(),q.end());if(s=="sample"){sample.insert(q);continue;}assert(known.insert(q).second);if(tag==0)assert(safe.insert(q).second);
  }
  assert(known.size()==1423 && safe.size()==626);
  Q p{};std::iota(p.begin(),p.end(),0);
  do {
    
    Lab l{};
    for(int i=0;i<9;++i){l.r[p[i]]=i/3;l.c[p[i]]=i%3;}
    labelings.push_back(l);
  }while(std::next_permutation(p.begin(),p.end()));
  assert(labelings.size()==362880 && sample.size()==40);
  Q q{};gen(q,0,34,1);
  assert(nsh==5708&&tall==118030185);
  std::cout<<"plans "<<plancount<<"; covered additional shapes "<<some<<"; wholly covered "<<full<<"; additional labelled profiles "<<exact<<'\n';
}
