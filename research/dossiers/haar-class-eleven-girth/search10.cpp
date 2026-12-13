#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using V=std::array<int,128>;
std::map<std::vector<int>,std::vector<std::string>> five;
std::vector<std::string> six;
std::vector<std::string> allfour;
std::map<std::vector<int>,std::vector<std::string>> four;
std::string w;
int limit,best=999;
long long n5=0,n4=0;
std::string rev(std::string x){std::reverse(x.begin(),x.end());return x;}
void test(const std::string& a,const std::string& b,const char* tag){
 std::string s;
 for(char c:a+b+rev(a)+rev(b)){if(!s.empty()&&s.back()==c)s.pop_back();else s+=c;}
 size_t i=0,j=s.size();while(i+1<j&&s[i]==s[j-1]){++i;--j;}
 if(j>i&&j-i<size_t(best)){best=j-i;std::cout<<best<<" "<<a<<" "<<b<<" "<<tag<<" "<<s.substr(i,j-i)<<std::endl;}
}
void run(const V& a,int last,int d){
 if(d>=4&&d%2==0&&std::all_of(a.begin()+2,a.begin()+16,[](int x){return x==0;})){
   ++n4;
   for(auto &q:six)test(w,q,"4+6");
   allfour.push_back(w);
   if(std::all_of(a.begin()+16,a.begin()+32,[](int x){return x==0;})){
      ++n5;auto &b=five[std::vector<int>(a.begin()+32,a.begin()+64)];
      for(auto& q:b)test(w,q,"same5");b.push_back(w);
      if(std::all_of(a.begin()+32,a.begin()+64,[](int x){return x==0;})){for(auto&q:allfour)test(w,q,"6+4");six.push_back(w);}
   }

 }
 if(d==limit)return;
 for(int c=0;c<3;c++)if(c!=last){
  w+=char('0'+c);
  if(!c)run(a,c,d+1);
  else {V x=a;int bit=c-1;
   if(d%2==0){for(int i=2+bit;i<128;i+=2)x[i]+=a[i/2];}
   else {for(int i=2+bit;i<128;i+=2)x[i]-=x[i/2];}
   run(x,c,d+1);}
  w.pop_back();
 }
}
int main(int argc,char** argv){limit=(argc==2?std::stoi(argv[1]):22);assert(limit<=26);V i{};i[1]=1;run(i,-1,0);std::cout<<"counts "<<n4<<" "<<n5<<" "<<six.size()<<"\n";}
