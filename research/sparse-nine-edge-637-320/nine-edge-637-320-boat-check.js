const U=[0,1,2,3],roles=[0,1,2,3,4,5,6,7],edges=[[0,2],[0,3],[0,4],[2,5],[3,6],[4,7],[1,5],[1,6],[1,7]];
let seed=12835;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const s=(a,f)=>a.reduce((t,x)=>t+f(x),0),p=(a,f)=>a.reduce((t,x)=>t*f(x),1);
function rec(roles,domains,f,x=[]){if(!roles.length)return f(x);const [a,...b]=roles;return s(domains[a],y=>{let z=x.slice();z[a]=y;return rec(b,domains,f,z);});}
let n=0,nz=0,li=0,re=0,le=0;
for(let test=0;test<9;test++){
 const S=U.map(()=>U.map(()=>false));for(const x of U)for(const y of U)if(y<x)S[x][y]=S[y][x]=test<6||rng()%5!==0;
 const W=roles.map(()=>[]), w=roles.map(()=>U.map(()=>((rng()>>>13)%5)-2));
 for(const [a,b]of edges)W[a][b]=U.map(i=>U.map(j=>S[i][j]?((rng()>>>14)%5)-2:0));
 for(const squeeze of [false,true]){
  const D=roles.map((_,i)=>squeeze&&i%3===1?[1,2,3]:U);
  const actual=rec(roles,D,x=>p(edges,([a,b])=>W[a][b][x[a]][x[b]])*p(roles,v=>w[v][x[v]]));
  const mk=(hub,sub)=>{
   const A=new Map();
   for(const c of D[hub])rec(sub,D,x=>{
    if(!sub.every(i=>S[c][x[i]]))return 0;
    const [a,b,d]=sub.map(i=>x[i]), k=a+":"+b+":"+d;
    const v=w[hub][c]*p(sub,j=>W[hub][j][c][x[j]]*w[j][x[j]]);
    A.set(k,(A.get(k)??0)+v);return 0;
   });
   const B=U.map(()=>[]);
   for(const [k,v] of A){const [i,j,l]=k.split(":").map(Number);B[i].push([j,l,v]);}
   return B;
  };
  const A=mk(0,[2,3,4]),B=mk(1,[5,6,7]);
  const middle=(j,k,l,m)=>W[3][6][j][l]*W[4][7][k][m];
  for(const cap of [0,3,5,15,16,20]){
   let total=0;
   for(const x of U)for(const y of U)if(S[x][y]&&A[x].length<=cap&&B[y].length<=cap){
    li++;
    total+=W[2][5][x][y]*s(A[x],([j,k,w])=>s(B[y],([l,m,v])=>w*v*middle(j,k,l,m)));
   }
   for(const x of U)if(A[x].length>cap){
    le++;const Y=U.map(()=>U.map(()=>0));
    for(const y of U)for(const [l,m,v] of B[y])Y[l][m]+=v*W[2][5][x][y];
    total+=s(A[x],([j,k,v])=>v*s(U,l=>s(U,m=>Y[l][m]*middle(j,k,l,m))));
   }
   for(const y of U)if(B[y].length>cap){
    re++;const X=U.map(()=>U.map(()=>0));
    for(const x of U)if(A[x].length<=cap)for(const [j,k,v]of A[x])X[j][k]+=v*W[2][5][x][y];
    total+=s(B[y],([l,m,v])=>v*s(U,j=>s(U,k=>X[j][k]*middle(j,k,l,m))));
   }
   if(total!==actual)throw Error([total,actual,cap]);n++;if(total)nz++;
  }
 }
}
if(n!==108||!nz||!li||!le||!re)throw Error("coverage");
console.log({signed:n,nonzero:nz,light:li,heavyLeft:le,heavyRight:re});
