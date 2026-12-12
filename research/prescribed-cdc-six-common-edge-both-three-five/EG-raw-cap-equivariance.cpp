#define ZERO_H_LIBRARY
#include "zero_h.cpp"
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();
 ifstream in(argv[1]);F f;C c;
 uint64_t rows=0,richRows=0,tests=0,richTests=0,err=0,richErr=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(auto&z:c.a){int a;if(!(in>>a)||a<1||a>=18)return 3;z=a;}
  ++rows;bool is=rich(f);richRows+=is;
  for(int p=0;p<120;p++)if(tr(f,pl[p])==f){
   ++tests;richTests+=is;
   if(cp(c,p).a!=c.a){++err;richErr+=is;}
  }
 }
 cout<<"raw cap stabilizer audit rows "<<rows<<" rich "<<richRows<<" tests "<<tests<<" rich "<<richTests<<" mismatches "<<err<<" rich "<<richErr<<endl;
 return err?4:0;
}
