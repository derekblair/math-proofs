#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Path=array<vector<int>,4>;
vector<int> load[4];
int layer;
int bits[4][4096],occ[4096];
int bound[]={17,0,17,14,14};
int type;
int leaf(int i,int c){return c<<(2*i);}
Path advance(Path const&P,int x){
 Path Q;++layer;
 for(int a=1;a<=3;a++)for(int f:P[a])for(int b=1;b<=3;b++)if(a!=b){
  if(x!=6){
    int g=f^leaf(x,a^b);
    if(bits[b][g]!=layer)bits[b][g]=layer,Q[b].push_back(g);
  }else
   for(int g:load[a^b]){
    g^=f;if(bits[b][g]!=layer)bits[b][g]=layer,Q[b].push_back(g);
   }
 }
 return Q;
}
bool unlock(Path const&P){
 for(int c=1;c<=3;c++)for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  bool hit=false;
  for(int x:P[c]){
   int m=(x>>(2*i))&3,y=x^leaf(i,m)^leaf(j,m);
   if(++occ[y]==4){hit=true;break;}
  }
  for(int x:P[c]){
    int m=(x>>(2*i))&3,y=x^leaf(i,m)^leaf(j,m);
    occ[y]=0;
  }
  if(hit)return true;
 }
 return false;
}
set<string> out;
vector<array<int,6>> group;
bool shortMono(const string&s){
 int n=s.size();
 for(int i=2;i<n;i++)if(s[i]==s[i-1]&&s[i]==s[i-2])return false;
 bool done[6][6]={};
 for(int j=2;j<n-1;j++){
  for(int h=0;h<j-2;h++)if(s[h]!=s[j-2])done[s[h]-'0'][s[j-2]-'0']=done[s[j-2]-'0'][s[h]-'0']=true;
  for(int k=j+1;k<n;k++)if(done[s[j]-'0'][s[k]-'0'])return false;
 }
 return true;
}
bool shape(string const&w){
 auto q=w.find('6');
 if(q==string::npos){
  set<char>S;for(char c:w)if(c<'0'+type)S.insert(c);
  return S.size()<=1&&shortMono(w);
 }
 auto a=w.substr(0,q),b=w.substr(q+1);if(!shortMono(a)||!shortMono(b))return false;
 set<char>L(a.begin(),a.end()),R(b.begin(),b.end()),both;
 set_intersection(L.begin(),L.end(),R.begin(),R.end(),inserter(both,both.end()));
 if(both.size()>1)return false;
 vector<char>X,Y;
 for(char c:L)if(c<'0'+type)X.push_back(c);
 for(char c:R)if(c<'0'+type)Y.push_back(c);
 if(X.size()>1||Y.size()>1)return false;
 if(X.empty()||Y.empty()||X[0]==Y[0])return true;
 return type==4&&(X[0]-'0')/2!=(Y[0]-'0')/2;
}
string canon(string s){
 string r=s;
 for(int d=0;d<2;d++,reverse(s.begin(),s.end()))for(auto const&g:group){
  map<int,int>M;
  for(int i=0;i<type;i++)M[i]=g[i];
  string z;int q=type;
  for(char c:s)if(c=='6')z+=c;
  else{
   int a=c-'0';if(!M.contains(a))M[a]=q++;
   z+=char('0'+M[a]);
  }
  r=min(r,z);
 }
 return r;
}
void rec(string& str,Path const&P,int next){
 if(unlock(P))return;
 if(type==0||str.find('6')!=string::npos){
   assert(str.size()<=bound[type]);out.insert(canon(str));
 }
 for(int i=0;i<=min(5,next);i++){
  str+='0'+i;
  if(shape(str))rec(str,advance(P,i),next+(i==next));
  str.pop_back();
 }
 if(type&&str.find('6')==string::npos){
  str+='6';if(shape(str))rec(str,advance(P,6),next);str.pop_back();
 }
}
vector<int> cherry(int i,int j,int c){
 vector<int> S;for(int a=1;a<=3;a++)if(a!=c)S.push_back(leaf(i,a)^leaf(j,c^a));return S;
}
int main(int argc,char**argv){
 assert(argc==2);type=stoi(argv[1]);assert(type==0||type>=2&&type<=4);
 for(int c=1;c<=3;c++){
  if(type==2)load[c]=cherry(0,1,c);
  else if(type)for(int a=1;a<=3;a++)if(a!=c)
   for(int f:cherry(0,1,a)){
    if(type==3)load[c].push_back(f^leaf(2,c^a));
    else for(int g:cherry(2,3,c^a))load[c].push_back(f^g);
   }
 }
 array<int,6>P{};iota(P.begin(),P.end(),0);
 do{
  if(type==3&&P[2]!=2)continue;
  if(type==4&&P[0]/2!=P[1]/2)continue;
  group.push_back(P);
 }while(next_permutation(P.begin(),P.begin()+type));
 string str;Path A;A[1].push_back(0);rec(str,A,type);
 ofstream o("AUDIT-"+to_string(type)+".txt");
 for(auto const&w:out)o<<(w.empty()?"-":w)<<"\n";
 cout<<"type "<<type<<" exact normalized survivors "<<out.size()<<"\n";
}
