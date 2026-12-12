#include <array>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include <algorithm>
using namespace std;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
int main(int argc,char**argv){
 int n=2*atoi(argv[1]);
 const bool degreeSix=argc>2 && string(argv[2])=="6";
 string l;long index=0,un=0,two=0,binary=0;
 vector<unsigned> W;
 for(unsigned s=0;s<(1u<<n);s++)if(pc(s)<=7)W.push_back(s);
 while(getline(cin,l)){
  size_t sem=l.find(';');
  if(sem==string::npos)return 2;
  istringstream a(l.substr(0,sem)),b(l.substr(sem+1));
  char A,sep;int z;a>>A>>z;
  vector<int>d(n);int base=degreeSix?6:7;
  for(int&i:d){int t;a>>t;i=pc(t);base=max(base,i);}
  if(degreeSix && base>6){cout<<"X "<<index<<'\n'; index++; continue;}
  const int bound=degreeSix?23:7*base-21;
  vector<pair<unsigned,int>> types;
  unsigned M,H;
  while(b>>M>>sep>>H)types.emplace_back(M,pc(H));
  const auto linecheck=[&](unsigned w,unsigned doubleBits){
   if(pc(w)+pc(doubleBits)>7)return false;
   int val=z;
   for(unsigned S=w;S;S&=S-1)val+=base-d[lo(S)];
   for(unsigned S=doubleBits;S;S&=S-1)val+=base-d[lo(S)];
   if(val>bound)return false;
   for(auto[A,h]:types)if(pc(w&A)+pc(doubleBits&A)<h)return false;
   return true;
  };
  bool yes=false;
  for(unsigned w:W)if(linecheck(w,0)){yes=true;binary++;cout<<index<<" "<<w<<" 0\n";break;}
  if(!yes){
   for(unsigned w:W){
    for(unsigned q=w;q;q&=q-1){unsigned r=q&-q;
     if(linecheck(w,r)){yes=true;two++;cout<<index<<" "<<w<<" "<<r<<'\n';break;}
    }if(yes)break;
   }
  }
  if(!yes){un++;cout<<"U "<<index<<" "<<z<<" "<<base<<" "<<types.size()<<'\n';}
  index++;
 }
 cerr<<"matched "<<n/2<<" charts "<<index<<" binary "<<binary<<" one double "<<two<<" uncovered "<<un<<'\n';
}
