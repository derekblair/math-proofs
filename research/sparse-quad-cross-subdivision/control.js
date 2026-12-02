"use strict";
const N=[0,1,2,3,4],E=[[0,1],[2,3],[0,4],[4,2],[0,5],[5,3],[1,6],[6,2],[1,7],[7,3]];
const Wit={'0,2':4,'0,3':5,'1,2':6,'1,3':7};
const wit=(a,b)=>Wit[[Math.min(a,b),Math.max(a,b)].join()];
let seed=47933121,H,F,U;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
function lit(){
 let A=[],sum=0;function rec(i,z){if(!z)return;if(i===8){sum+=z;return;}
  for(const x of N){A.push(x);let w=U[i][x];for(let j=0;j<E.length;j++){let [a,b]=E[j];if(Math.max(a,b)===i)w*=F[j][A[a]][A[b]];}rec(i+1,z*w);A.pop();}
 }rec(0,1);return sum;
}
function W(a,b,x,y){
 const i=E.findIndex(([c,d])=>c===a&&d===b);if(i>=0)return F[i][x][y];
 const j=E.findIndex(([c,d])=>d===a&&c===b);if(j<0)throw Error('bad orientation');return F[j][y][x];
}
const path=(u,v)=>{
 const c=wit(u,v);
 if(c===undefined)throw Error('not a virtual edge');
 return N.map(a=>N.map(b=>N.reduce((s,w)=>s+W(u,c,a,w)*U[c][w]*W(c,v,w,b),0)));
};
function fill(o){
 const [u,v,x,y]=o, P=path(u,x),Q=path(u,y),R=path(v,x),S=path(v,y);let z=0;
 for(let a of N)for(let b of N)if(H[a][b]){
  let w=0;for(let c of N)for(let d of N)if(H[c][d])w+=W(x,y,c,d)*U[x][c]*U[y][d]*P[a][c]*Q[a][d]*R[b][c]*S[b][d];
  z+=w*W(u,v,a,b)*U[u][a]*U[v][b];
 }
 return z;
}
function fullTags(o){
 const [u,v,x,y]=o,p=wit(u,x),q=wit(u,y),r=wit(v,x),s=wit(v,y),L=new Map(),R=new Map();
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[a][c]&&H[a][d])for(let e of N)for(let f of N)if(H[b][e]&&H[b][f]){
  const k=[c,d,e,f].join(),w=W(u,v,a,b)*U[u][a]*U[v][b]*W(u,p,a,c)*W(u,q,a,d)*W(v,r,b,e)*W(v,s,b,f)*U[p][c]*U[q][d]*U[r][e]*U[s][f];
  L.set(k,(L.get(k)||0)+w);
 }
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[a][c]&&H[b][d])for(let e of N)for(let f of N)if(H[a][e]&&H[b][f]){
  const k=[c,d,e,f].join(),w=W(x,y,a,b)*U[x][a]*U[y][b]*W(p,x,c,a)*W(q,y,d,b)*W(r,x,e,a)*W(s,y,f,b);
  R.set(k,(R.get(k)||0)+w);
 }
 let z=0;for(const [k,w] of L)z+=w*(R.get(k)||0);return z;
}
function one(o,t){
 const [u,v,x,y]=o,r=wit(v,x),s=wit(v,y),P=path(u,x),Q=path(u,y),L=new Map(),R=new Map(),J=[];
 function row(M,t,a,z){if(!M.has(t))M.set(t,new Map());const Z=M.get(t);Z.set(a,(Z.get(a)||0)+z);}
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[b][c]&&H[b][d]){
  row(L,[c,d].join(),a,W(u,v,a,b)*U[v][b]*W(v,r,b,c)*W(v,s,b,d)*U[r][c]*U[s][d]);}
 for(let x0 of N)for(let y0 of N)if(H[x0][y0]){
  const j=J.length;J.push([x0,y0]);
  for(let c of N)for(let d of N)if(H[x0][c]&&H[y0][d])row(R,[c,d].join(),j,W(x,y,x0,y0)*U[x][x0]*U[y][y0]*W(r,x,c,x0)*W(s,y,d,y0));
 }
 const finish=(a,j)=>U[u][a]*P[a][J[j][0]]*Q[a][J[j][1]];
 let light=0,heavy=0,K=[];
 for(let [k,L0] of L){const R0=R.get(k);if(!R0)continue;
  if(Math.min(L0.size,R0.size)>t)K.push(k);
  else for(let [a,w] of L0)for(let [j,z] of R0)light+=w*z*finish(a,j);
 }
 for(let a of N)for(let j=0;j<J.length;j++){let q=0;for(let k of K)q+=(L.get(k).get(a)||0)*(R.get(k).get(j)||0);heavy+=q*finish(a,j);}
 return [light,heavy];
}
function gaps(o){
 const [u,v,x,y]=o,t=wit(v,y),P=path(u,x),Q=path(u,y),R=path(v,x),L=new Map(),RR=new Map();
 function put(M,k,z){M.set(k,(M.get(k)||0)+z);}
 for(let a of N)for(let d of N)if(H[a][d])for(let c of N)if(H[d][c])for(let b of N)
  put(L,[a,b,c].join(),W(u,v,a,d)*W(v,t,d,c)*U[v][d]*R[d][b]);
 for(let b of N)for(let e of N)if(H[b][e])for(let c of N)if(H[e][c])for(let a of N)
  put(RR,[a,b,c].join(),W(x,y,b,e)*W(t,y,c,e)*U[y][e]*Q[a][e]);
 let z=0;for(let a of N)for(let b of N)for(let c of N){const k=[a,b,c].join();z+=(L.get(k)||0)*(RR.get(k)||0)*P[a][b]*U[u][a]*U[x][b]*U[t][c];}
 return z;
}
function lone(q,want,out){let o=[0,1,2,3];if(q===1)o=[1,0,2,3];else if(q===2)o=[2,3,0,1];else if(q===3)o=[3,2,0,1];
 for(const cut of [0,2,20]){const [a,b]=one(o,cut);same(a+b,want,'one',out);out.light+=!!a;out.heavy+=!!b;}}
function same(a,b,k,out){if(a!==b)throw Error(JSON.stringify({a,b,k}));out[k]++;out.checks++;out.nonzero+=!!a;}
const out={checks:0,nonzero:0,side:0,allLow:0,one:0,gap:0,light:0,heavy:0};
for(let i=0;i<32;i++){
 H=N.map(()=>N.map(()=>false));for(let a of N)for(let b=0;b<a;b++)H[a][b]=H[b][a]=(rand()>>>29)>0;
 F=E.map(()=>N.map(a=>N.map(b=>H[a][b]?Number((rand()>>>19)%7)-3:0)));
 const raw=Array.from({length:8},()=>N.map(()=>Number((rand()>>>21)%5)-2));
 for(let mask=0;mask<16;mask++){
  const high=k=>(mask>>k)&1, hs=[0,1,2,3].filter(high);
  U=raw.map((r,k)=>r.map((w,i)=>k>=4?w:(high(k)===(i>=2?1:0)?w:0)));
  const want=lit();
  if((high(0)&&high(1))||(high(2)&&high(3)))same(fill(high(0)&&high(1)?[0,1,2,3]:[2,3,0,1]),want,'side',out);
  else if(!hs.length)same(fullTags([0,1,2,3]),want,'allLow',out);
  else if(hs.length===1)lone(hs[0],want,out);
  else {
   const [a,b]=hs, o=[a,1-a,b,5-b];
   same(gaps(o),want,'gap',out);
   lone(a,want,out);lone(b,want,out);same(fullTags(o),want,'allLow',out);
  }
 }
}
console.log(JSON.stringify(out));
