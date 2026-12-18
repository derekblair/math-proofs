"use strict";
const E=[[0,2],[2,1],[0,3],[3,1],[0,4],[4,5],[5,6],[6,1]],N=[0,1,2,3,4],n=N.length;
let seed=731151;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
let H,F,w;
function literal(){
 let Q=[],s=0;function rec(i,c){if(c===0)return;if(i===7){s+=c;return;}
 for(const x of N){Q.push(x);let p=w[i][x];for(let j=0;j<E.length;j++){const [a,b]=E[j];if(Math.max(a,b)===i)p*=F[j][Q[a]][Q[b]];}rec(i+1,c*p);Q.pop();}
 }rec(0,1);return s;
}
function con(cut){
 const L=new Map(),R=new Map();
 function put(M,k,x,v){if(!M.has(k))M.set(k,new Map());const row=M.get(k);row.set(x,(row.get(x)||0)+v);}
 for(const x of N)for(const a of N)for(const b of N)for(const p of N)if(H[x][a]&&H[x][b]&&H[x][p]){
  put(L,[a,b].join(),p,w[0][x]*w[2][a]*w[3][b]*w[4][p]*F[0][x][a]*F[2][x][b]*F[4][x][p]);
  put(R,[a,b].join(),p,w[1][x]*w[6][p]*F[1][a][x]*F[3][b][x]*F[7][p][x]);
 }
 const P=N.map(p=>N.map(r=>N.reduce((s,q)=>s+w[5][q]*F[5][p][q]*F[6][q][r],0)));
 let lo=0,hi=0;
 for(let [k,A] of L){let B=R.get(k);if(!B)continue;
  if(A.size>cut||B.size>cut){const mid=N.map(q=>[...A].reduce((s,[p,c])=>s+c*F[5][p][q],0)*w[5][q]);
   for(let [r,b] of B)hi+=b*N.reduce((s,q)=>s+mid[q]*F[6][q][r],0);
  }else for(const [p,a] of A)for(const [r,b] of B)lo+=a*P[p][r]*b;
 }return [lo,hi];
}
let checks=0,nonzero=0,heavy=0,light=0;
for(let j=0;j<32;j++){
 H=N.map(()=>N.map(()=>false));for(let a of N)for(let b=0;b<a;b++)H[a][b]=H[b][a]=(rnd()>>>29)>0;
 F=E.map(()=>N.map(a=>N.map(b=>H[a][b]?Number((rnd()>>>21)%7)-3:0)));
 w=Array.from({length:7},()=>N.map(()=>Number((rnd()>>>21)%5)-2));
 const z=literal();
 for(let t of [0,2,n]){let [a,b]=con(t);if(a+b!==z)throw Error('theta');checks++;nonzero+=!!z;light+=!!a;heavy+=!!b;}
}
console.log(JSON.stringify({checks,nonzero,light,heavy}));
