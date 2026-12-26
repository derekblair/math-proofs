const U=[0,1,2,3,4],N=U.length;
const sum=(a,f)=>a.reduce((s,x)=>s+f(x),0),prod=(a,f)=>a.reduce((s,x)=>s*f(x),1),adj=[0,1,2,3,4];
let seed=6321;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
function loop(R,D,f,x=[]){if(!R.length)return f(x);const [r,...t]=R;return sum(D[r],a=>{let p=x.slice();p[r]=a;return loop(t,D,f,p)});}
const tr=A=>U.map(i=>U.map(j=>A[j][i]));
const hist={},nz={};
function check(name,x,y){if(x!==y)throw Error(JSON.stringify([name,x,y]));hist[name]=(hist[name]??0)+1;if(x)nz[name]=(nz[name]??0)+1;}
for(const L of [1,2,3])for(const diag of [0,1])for(let test=0;test<6;test++){
 const V=Array.from({length:4+L},(_,i)=>i), path=[0,...V.slice(5),4];
 const es=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,4],[3,4],...path.slice(1).map((y,i)=>[path[i],y])];
 if(diag)es.push([2,3]);
 const S=U.map(()=>U.map(()=>0));for(let i of U)for(let j of U)if(i>j)S[i][j]=S[j][i]=(test<3||rnd()%4!==0)?1:0;
 const NB=S.map(a=>U.filter(i=>a[i]));
 const W=V.map(()=>[]),un=V.map(()=>U.map(()=>((rnd()>>>13)%5)-2));
 for(const [i,j] of es){W[i][j]=S.map(a=>a.map(z=>z?((rnd()>>>13)%5)-2:0));W[j][i]=tr(W[i][j]);}
 const one=(i,j,k,l)=>W[i][j][k][l];
 for(const B of [[0,1],U.slice(2)]){
  const D=V.map((_,i)=>i===0?B:U);
  const orig=loop(V,D,x=>prod(es,([u,v])=>one(u,v,x[u],x[v]))*prod(V,u=>un[u][x[u]]));
  const pair=(x,y)=>diag?one(2,3,x,y):1;
  let q=new Map();
  let v=0;
  for(const a of B)for(const b of NB[a])for(const x of NB[a])for(const y of NB[a])for(const p of NB[a]){
   const w=un[0][a]*un[1][b]*un[2][x]*un[3][y]*one(0,1,a,b)*one(0,2,a,x)*one(0,3,a,y)*one(1,2,b,x)*one(1,3,b,y)*pair(x,y)*one(0,path[1],a,p);
   if(L===1)v+=w*one(2,4,x,p)*one(3,4,y,p)*un[4][p];
   else {const key=N*N*x+N*y+p;q.set(key,(q.get(key)??0)+w*un[path[1]][p]);}
  }
  for(const [k,w] of q){const x=Math.floor(k/(N*N)), y=Math.floor(k/N)%N,p=k%N;
   const star=z=>one(2,4,x,z)*one(3,4,y,z)*un[4][z];
   if(L===2)v+=w*sum(NB[p],z=>star(z)*one(path[1],4,p,z));
   else {
    const qrole=path[2];
    v+=w*sum(U,z=>star(z)*sum(NB[p],h=>un[qrole][h]*one(path[1],qrole,p,h)*one(qrole,4,h,z)*S[h][p]));
   }
  }check("tiny"+L+"diag"+diag,v,orig);
  for(const cap of [0,1,3,N]){
   const z=sum(B,a=>{
    let row=U.map(i=>i===a?un[0][a]:0);
    for(let i=1;i<path.length;i++){
     const [p,q]=path.slice(i-1,i+1);row=U.map(j=>sum(U,x=>row[x]*one(p,q,x,j))*un[q][j]);
    }
    const near=NB[a];
    const low=U.filter(c=>near.filter(x=>S[c][x]).length<=cap);
    const hi=U.filter(c=>!low.includes(c));
    const base=(x,y)=>sum(near,b=>un[1][b]*one(0,1,a,b)*one(1,2,b,x)*one(1,3,b,y));
    const base2=(x,y)=>base(x,y)*pair(x,y)*un[2][x]*un[3][y]*one(0,2,a,x)*one(0,3,a,y);
    const lo=sum(low,c=>row[c]*sum(near.filter(x=>S[c][x]),x=>sum(near.filter(y=>S[c][y]),y=>base2(x,y)*one(2,4,x,c)*one(3,4,y,c))));
    const hv=sum(near,x=>sum(near,y=>base2(x,y)*sum(hi,c=>row[c]*one(2,4,x,c)*one(3,4,y,c))));
    return lo+hv;
   });check("pin"+L+"diag"+diag,z,orig);
  }
 }
}
if(Object.values(hist).reduce((a,b)=>a+b,0)!==360||Object.keys(nz).length!==12)throw Error(JSON.stringify({hist,nz}));
// 2 − 35/2000 + (35/1000)^2/(14/5) = 5552225/2800000.
if(5552225>=1983*2800|| 2-.035/2+.035*.035/2.8>=1.983)throw Error("budget");
console.log({hist,nz});