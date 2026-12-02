int gap(int l,int r){return ((1<<r)-1)^((1<<l)-1);}
int support(const vector<int>&D,int x){
 int l=0,r=4;
 for(int a=0;a<3;a++){
  if(D[x]>>a&1)l=max(l,a+1);
  if(D[a]>>x&1)r=min(r,a+1);
 }
 assert(l<r);return gap(l,r);
}
vector<int> I,T;
void classify(int u,const vector<int>&D){
 int a=support(D,3),k=D.size()-3;
 I[u]=a;T[u]=0;
 if(k==1){T[u]=1;return;}
 for(int x=3;x<(int)D.size();x++){
  if(support(D,x)!=a)return;
  for(int y=x+1;y<(int)D.size();y++)if(!((D[x]>>y&1)||(D[y]>>x&1)))return;
 }
 T[u]=k;
}
struct Cover{
 int used=0, single=0;
 bool push(int u,Cover& c)const{
   c=*this;
   if(!T[u])return true;
   c.used|=1<<I[u]; if(T[u]==1)c.single|=1<<I[u];
   for(int x=c.single;x;x&=x-1){
    int a=__builtin_ctz(x),s=0;
    for(int m=(a-1)&a;m;m=(m-1)&a)if(c.used>>m&1)s|=m;
    if(s==a)return false;
   }
   return true;
 }
};
