#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <algorithm>
using V=std::array<int,64>;
using B=std::map<std::vector<int>,std::vector<std::string>>;
B b3,b4;
std::vector<std::string> t5;
std::string w; int limit, best=999;
std::string rev(std::string x){std::reverse(x.begin(),x.end());return x;}
void test(const std::string& a,const std::string& b,const char* tag){
 std::string s;for(char c:a+b+rev(a)+rev(b)){if(!s.empty()&&s.back()==c)s.pop_back();else s+=c;}
 int i=0,j=s.size();while(i+1<j&&s[i]==s[j-1]){++i;--j;}
 if(j>i&&j-i<best){best=j-i;std::cout<<best<<" "<<a<<" "<<b<<" "<<tag<<" "<<s.substr(i,j-i)<<std::endl;}
}
void run(const V& a,int last,int d){
 if(d>=4&&d%2==0){
  bool f3=std::all_of(a.begin()+2,a.begin()+8,[](int x){return x==0;});
  if(f3){
   auto &bb=b3[std::vector<int>(a.begin()+8,a.end())];for(auto &q:bb)test(w,q,"3/6");bb.push_back(w);
   bool f4=std::all_of(a.begin()+8,a.begin()+16,[](int x){return x==0;});
   if(f4){
    auto &cc=b4[std::vector<int>(a.begin()+16,a.begin()+32)];for(auto&q:cc)test(w,q,"4/5");cc.push_back(w);
    bool f5=std::all_of(a.begin()+16,a.begin()+32,[](int x){return x==0;});
    if(f5){for(auto&[k,vs]:b4)for(auto&q:vs)test(w,q,"5/4");t5.push_back(w);}
    else for(auto&q:t5)test(w,q,"4/5-different");
   }
  }
 }
 if(d==limit)return;
 for(int c=0;c<3;c++)if(c!=last){
  w+=char('0'+c);
  if(!c)run(a,c,d+1);
  else {V x=a;int bit=c-1;if(d%2==0){for(int i=2+bit;i<64;i+=2)x[i]+=a[i/2];}
   else {for(int i=2+bit;i<64;i+=2)x[i]-=x[i/2];}
   run(x,c,d+1);}
  w.pop_back();
 }
}
int main(int argc,char** argv){limit=(argc==2?std::stoi(argv[1]):22);assert(limit<=24);V i{};i[1]=1;run(i,-1,0);std::cout<<"keys "<<b3.size()<<" "<<b4.size()<<" "<<t5.size()<<"\n";}
