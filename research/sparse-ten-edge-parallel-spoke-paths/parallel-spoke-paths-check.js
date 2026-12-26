const U=[0,1,2,3],N=U.length;
let seed=16647;
const r=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
const sum=(v,f)=>v.reduce((a,b)=>a+f(b),0),prod=(v,f)=>v.reduce((a,b)=>a*f(b),1);
function assigns(R,D,f,x=[]){if(!R.length)return f(x);
const [i,...j]=R;return sum(D[i],v=>{const y=x.slice();y[i]=v;return assigns(j,D,f,y)});}
const trans=A=>U.map(i=>U.map(j=>A[j][i]));
const log={}, nz={};
function chk(k,v,z){if(v!==z)throw Error([k,v,z]);log[k]=(log[k]??0)+1;if(v)nz[k]=(nz[k]??0)+1;}
const profiles=[[2,2],[1,3],[3,4],[1,2,2],[1,1,1,1]];
for(const [profile_id,L] of profiles.entries())for(const joint of [0,1])for(let tt=0;tt<5;tt++){
 const t=L.length, C=Array.from({length:t},(_,i)=>3+i); let n=3+t;
 const path=L.map((k,i)=>[0,...Array.from({length:k-1},()=>n++),C[i]]);
 const roles=Array.from({length:n},(_,i)=>i);
 const e=[[0,1],[0,2],...C.flatMap(v=>[[1,v],[2,v]]),...path.flatMap(P=>P.slice(1).map((v,i)=>[P[i],v]))];
 if(joint)e.push([1,2]);
 const S=U.map(()=>U.map(()=>0));for(const x of U)for(const y of U)if(y<x)S[x][y]=S[y][x]=tt<4||r()%5!==0?1:0;
 const NB=S.map(q=>U.filter(i=>q[i]));
 const W=roles.map(()=>[]),w=roles.map(()=>U.map(()=>((r()>>>12)%5)-2));
 for(const [a,b]of e){W[a][b]=S.map(R=>R.map(v=>v?((r()>>>12)%5)-2:0));W[b][a]=trans(W[a][b]);}
 for(let mk=0;mk<2;mk++){
  const A=mk?[0,1]:[2,3],D=roles.map(i=>i===0?A:tt===4&&i===2?[0,2,3]:U);
  const expected=assigns(roles,D,x=>prod(e,([a,b])=>W[a][b][x[a]][x[b]])*prod(roles,a=>w[a][x[a]]));
  const pathRow=(P,z,unaryLast)=>{
   let out=U.map(i=>+(i===z));
   for(let j=1;j<P.length;j++){const a=P[j-1],b=P[j];
    out=U.map(y=>D[b].includes(y)?sum(U,x=>out[x]*W[a][b][x][y])*(j+1<P.length||unaryLast?w[b][y]:1):0);
   }return out;
  };
  const pr=path.map(P=>U.map(a=>pathRow(P.slice(1),a,false)));
  const hubs=[0,1,2,...path.map(P=>P[1])],tinyD=D.slice();
  const actual=assigns(hubs,tinyD,x=>{
   const z=x[0],p=x[1],q=x[2];
   if(!S[z][p]||!S[z][q])return 0;
   let wr=w[0][z]*w[1][p]*w[2][q]*W[0][1][z][p]*W[0][2][z][q]*(joint?W[1][2][p][q]:1);
   for(let j=0;j<t;j++){
    const B=path[j][1],b=x[B], c=C[j];if(!S[z][b])return 0;
    const val=L[j]===1?w[c][b]*W[1][c][p][b]*W[2][c][q][b]:
      w[B][b]*sum(D[c],h=>pr[j][b][h]*w[c][h]*W[1][c][p][h]*W[2][c][q][h]);
    wr*=W[0][B][z][b]*val;
   }return wr;
  });
  chk("tiny-"+profile_id+"-"+joint,actual,expected);
  for(const split of [0,1,3,N]){
   let v=0;
   for(const z of A){
    const X=NB[z].filter(x=>D[1].includes(x)),Y=NB[z].filter(y=>D[2].includes(y)), S1=path.map(P=>pathRow(P,z,true));
    const multiply=(x,y)=>w[0][z]*w[1][x]*w[2][y]*W[0][1][z][x]*W[0][2][z][y]*(joint?W[1][2][x][y]:1);
    const rows=C.map((c,j)=>{
     const lo=D[c].filter(u=>NB[u].filter(x=>X.includes(x)||Y.includes(x)).length<=split), hi=D[c].filter(u=>!lo.includes(u)), M=U.map(()=>U.map(()=>0));
     for(const u of lo)for(const x of NB[u])if(X.includes(x))for(const y of NB[u])if(Y.includes(y))
      M[x][y]+=S1[j][u]*W[1][c][x][u]*W[2][c][y][u];
     for(const x of X)for(const y of Y)M[x][y]+=sum(hi,u=>S1[j][u]*W[1][c][x][u]*W[2][c][y][u]);
     return M;
    });
    v+=sum(X,x=>sum(Y,y=>multiply(x,y)*prod(rows,R=>R[x][y])));
   }
   chk("restricted-"+profile_id+"-"+joint,v,expected);
  }
  for(const cap of [0,3]){
   let z=0;
   for(const a of A){
    const X=NB[a].filter(x=>D[1].includes(x)),Y=NB[a].filter(y=>D[2].includes(y)), S1=path.map(P=>pathRow(P,a,true));
    const fx=x=>w[1][x]*W[0][1][a][x],fy=y=>w[2][y]*W[0][2][a][y];
    const h=(x,y)=>prod(C,(c)=>sum(D[c],u=>S1[C.indexOf(c)][u]*W[1][c][x][u]*W[2][c][y][u]));
    if(joint){z+=w[0][a]*sum(X,x=>sum(Y.filter(y=>S[x][y]),y=>fx(x)*fy(y)*W[1][2][x][y]*h(x,y)));continue;}
    const XH=X.filter(x=>NB[x].length>cap),XL=X.filter(x=>!XH.includes(x)),YH=Y.filter(y=>NB[y].length>cap),YL=Y.filter(y=>!YH.includes(y));
    z+=w[0][a]*(sum(XH,x=>sum(Y,y=>fx(x)*fy(y)*h(x,y)))+sum(XL,x=>sum(YH,y=>fx(x)*fy(y)*h(x,y))));
    const LA=new Map(),RA=new Map();
    const add=(V,axis,f,M)=>{
     for(const u of V){const sub=D.slice();for(const c of C)sub[c]=D[c].filter(v=>S[u][v]);
     assigns(C,sub,x=>{
      const k=C.map(c=>x[c]).join();
      const ww=f(u)*prod(C,c=>W[axis][c][u][x[c]]*(axis===1?S1[C.indexOf(c)][x[c]]:1));
      M.set(k,(M.get(k)??0)+ww);return 0;
     });}
    };
    add(XL,1,fx,LA);add(YL,2,fy,RA);
    z+=w[0][a]*sum([...LA],([k,v])=>v*(RA.get(k)??0));
   }
   chk("generic-"+profile_id+"-"+joint,z,expected);
  }
 }
}
if(Object.values(log).reduce((a,b)=>a+b,0)!==700||Object.keys(nz).length!==30)throw Error(JSON.stringify({log,nz}));
console.log({total:700,nonzero:Object.values(nz).reduce((a,b)=>a+b,0),branches:Object.keys(log).length});