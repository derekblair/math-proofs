#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void req(bool ok){if(!ok)throw runtime_error("malformed or invalid positive-hint LRAT");}
struct ints {
 const char *p,*e;
 explicit ints(const string&s):p(s.data()),e(p+s.size()){}
 void ws(){while(p<e&&*p<=32)++p;}
 int get(){
  ws();req(p<e);int s=1,r=0;if(*p=='-'){++p;s=-1;}
  req(p<e&&*p>='0'&&*p<='9');
  for(;p<e&&*p>='0'&&*p<='9';++p){req(r<=200000000);r=r*10+*p-'0';}
  return s*r;
 }
 bool end(){ws();return p==e;}
};
int main(int argc,char**argv){
 req(argc==2);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 ifstream fi(argv[1]);req(bool(fi));
 string line,a,b;int n,m;
 getline(fi,line);
 istringstream h(line);req(bool(h>>a>>b>>n>>m)&&a=="p"&&b=="cnf"&&n>0&&m>=0);
 vector<vector<int>> db(m+1);
 vector<char> active(m+1,0);
 auto lit=[&](int x){req(x&&x>=-n&&x<=n);return (x>0?2*x:2*(-x)+1);};
 for(int j=1;j<=m;j++){
  req(bool(getline(fi,line)));ints p(line);int x;
  while((x=p.get())){lit(x);db[j].push_back(x);}
  req(p.end());active[j]=1;
 }
 while(getline(fi,line)){ints p(line);req(p.end());}
 vector<int> v(2*n+2,0);
 int high=m,add=0,del=0;bool empty=false;
 while(getline(cin,line)){
  ints p(line);const int id=p.get();p.ws();req(p.p<p.e);
  if(*p.p=='d'){
   req(id==high);++p.p;int x;
   while((x=p.get())){req(x>0&&x<=high&&active[x]);active[x]=0;vector<int>().swap(db[x]);++del;}
   req(p.end());continue;
  }
  req(!empty&&id>high);
  ++add;
  vector<int> c;int x;
  while((x=p.get())){int j=lit(-x);req(v[j^1]!=add);v[j]=add;c.push_back(x);}
  bool conflict=false;
  while((x=p.get())){
   req(!conflict&&x>0&&x<=high&&active[x]);
   int unset=0;
   for(int u:db[x]){
    int j=lit(u);
    req(v[j]!=add);
    if(v[j^1]!=add){req(unset==0);unset=j;}
   }
   if(unset)v[unset]=add;
   else conflict=true;
  }
  req(p.end()&&conflict);
  if(id>=int(db.size())){db.resize(id+1);active.resize(id+1,0);}
  high=id;empty=c.empty();db[id]=move(c);active[id]=1;
 }
 req(empty);
 cout<<"verified RUP additions "<<add<<" deletions "<<del<<'\n';
}
