"use strict";
const n=5,N=[0,1,2,3,4],E=[[0,1],[2,3],[0,4],[4,2],[0,5],[5,2],[1,6],[6,3],[1,7],[7,3]];
let seed=271884231;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
let H,F,U;const U0=0,V0=1,X0=2,Y0=3,P0=4,Q0=5,R0=6,S0=7;
function lit(){
 let A=[],sum=0;function rec(i,z){if(!z)return;if(i===8){sum+=z;return;}
  for(const x of N){A.push(x);let w=U[i][x];for(let j=0;j<E.length;j++){let [a,b]=E[j];if(Math.max(a,b)===i)w*=F[j][A[a]][A[b]];}rec(i+1,z*w);A.pop();}
 }rec(0,1);return sum;
}
function W(a,b,x,y){
 const i=E.findIndex(([c,d])=>c===a&&d===b);if(i>=0)return F[i][x][y];
 const j=E.findIndex(([c,d])=>d===a&&c===b);if(j<0)throw Error('unknown reversed edge');return F[j][y][x];
}
function paths(u,x,p,q){
 return N.map(a=>N.map(b=>[p,q].reduce((z,c)=>z*N.reduce((s,w)=>s+W(u,c,a,w)*U[c][w]*W(c,x,w,b),0),1)));
}
function bothHigh(o,leftHigh,rightHigh){
 const [u,v,x,y,p,q,r,s]=o, P=paths(u,x,p,q),Q=paths(v,y,r,s);
 let z=0;
 if(leftHigh===u&&rightHigh===v){
  for(let a of N)for(let b of N)if(U[u][a]&&U[v][b]&&H[a][b]){
   let z1=0;for(let d of N){let z2=0;for(let c of N)if(H[c][d])z2+=P[a][c]*U[x][c]*W(x,y,c,d);z1+=z2*Q[b][d]*U[y][d];}
   z+=z1*W(u,v,a,b)*U[u][a]*U[v][b];
  }
 }else if(leftHigh===u&&rightHigh===y){
  for(let a of N)for(let d of N){let m=0,k=0;
   for(let c of N)if(H[c][d])m+=P[a][c]*U[x][c]*W(x,y,c,d);
   for(let b of N)if(H[a][b])k+=Q[b][d]*U[v][b]*W(u,v,a,b);
   z+=m*k*U[u][a]*U[y][d];
  }
 }else throw Error('orientation');
 return z;
}
function fullTag(o){
 const [u,v,x,y,p,q,r,s]=o,M=new Map(),N0=new Map();let out=0;
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[a][c]&&H[a][d])for(let e of N)for(let f of N)if(H[b][e]&&H[b][f]){
  const key=[c,d,e,f].join(),f1=W(u,v,a,b)*U[u][a]*U[v][b]*W(u,p,a,c)*W(u,q,a,d)*W(v,r,b,e)*W(v,s,b,f)*U[p][c]*U[q][d]*U[r][e]*U[s][f];
  M.set(key,(M.get(key)||0)+f1);
 }
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[a][c]&&H[a][d])for(let e of N)for(let f of N)if(H[b][e]&&H[b][f]){
  const key=[c,d,e,f].join(),f1=W(x,y,a,b)*U[x][a]*U[y][b]*W(p,x,c,a)*W(q,x,d,a)*W(r,y,e,b)*W(s,y,f,b);
  N0.set(key,(N0.get(key)||0)+f1);
 }
 for(let [k,w] of M)out+=w*(N0.get(k)||0);return out;
}
function rowsTag(o,t){
 const [u,v,x,y,p,q,r,s]=o,Q=paths(v,y,r,s),A=new Map(),B=new Map();
 function put(M,k,j,w){if(!M.has(k))M.set(k,new Map());const R=M.get(k);R.set(j,(R.get(j)||0)+w);}
 for(let a of N)for(let b of N)if(H[a][b])for(let c of N)for(let d of N)if(H[a][c]&&H[a][d]){
   const k=[c,d].join();put(A,k,b,W(u,v,a,b)*U[u][a]*W(u,p,a,c)*W(u,q,a,d)*U[p][c]*U[q][d]);
   put(B,k,b,W(x,y,a,b)*U[x][a]*W(p,x,c,a)*W(q,x,d,a));
 }
 let light=0,heavy=0,K=[];
 for(let [k,L] of A){const R=B.get(k);if(!R)continue;
  if(Math.min(L.size,R.size)>t)K.push(k);
  else for(let [a,w] of L)for(let [b,z] of R)light+=w*z*Q[a][b]*U[v][a]*U[y][b];
 }
 for(let a of N)for(let b of N){let temp=0;for(let k of K)temp+=(A.get(k).get(a)||0)*(B.get(k).get(b)||0);
  heavy+=temp*Q[a][b]*U[v][a]*U[y][b];}
 return [light,heavy];
}
const flipX=([u,v,x,y,p,q,r,s])=>[x,y,u,v,p,q,r,s],flipY=([u,v,x,y,p,q,r,s])=>[v,u,y,x,r,s,p,q];
let out={checks:0,nonzero:0,adjacent:0,opposite:0,allLow:0,mixed:0,light:0,heavy:0};
function test(a,b,k){if(a!==b)throw Error(JSON.stringify({a,b,k}));out.checks++;out.nonzero+=!!a;out[k]++;}
for(let j=0;j<32;j++){
 H=N.map(()=>N.map(()=>false));
 for(let a of N)for(let b=0;b<a;b++)H[a][b]=H[b][a]=(rand()>>>28)>1;
 F=E.map(()=>N.map(a=>N.map(b=>H[a][b]?Number((rand()>>>19)%7)-3:0)));
 const base=Array.from({length:8},()=>N.map(()=>Number((rand()>>>21)%5)-2));
 for(let mask=0;mask<16;mask++){
  U=base.map((row,k)=>row.map((w,i)=>k>=4?w:(((mask>>k)&1)===(i>=2?1:0))?w:0));
  const high=k=>(mask>>k)&1, want=lit();let o=[0,1,2,3,4,5,6,7];
  if((high(0)||high(2))&&(high(1)||high(3))){
   if(high(0)&&high(1))test(bothHigh(o,0,1),want,"adjacent");
   else if(high(2)&&high(3)){o=flipX(o);test(bothHigh(o,2,3),want,"adjacent");}
   else if(high(0)&&high(3))test(bothHigh(o,0,3),want,"opposite");
   else{o=flipX(o);test(bothHigh(o,2,1),want,"opposite");}
  }else if(!mask)test(fullTag(o),want,"allLow");
  else{
   if(high(0)||high(2))o=flipY(o);
   if(!high(o[1]))o=flipX(o);
   for(const cap of [0,2,n]){const [a,b]=rowsTag(o,cap);test(a+b,want,"mixed");out.light+=!!a;out.heavy+=!!b;}
  }
 }
}
console.log(JSON.stringify(out));
