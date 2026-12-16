#define HTARGET_LIBRARY
#include "HTARGET555.cpp"
int main(int argc,char**argv){
 init();initC();inits();demands();initMore(); ifstream in(argv[1]);F f;C c;
 size_t rows=0,diff=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int d;in>>d;c.a[j]=d;}
  for(int p=0;p<120;p++)if(tr(f,pl[p])==f && cp(c,p).a!=c.a)++diff;
  ++rows;
 }
 cout<<rows<<" "<<diff<<"\n";
}
