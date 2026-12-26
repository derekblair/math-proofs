"use strict";
const n=5, A=0,U=1,V=2,X=3,Y=4,P=5,Q=6;
const edges=[[A,U],[A,V],[U,V],[V,X],[X,Y],[Y,U],[A,P],[P,X],[A,Q],[Q,Y]];
let seed=981183;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const vs=Array.from({length:n},(_,i)=>i);
function instance(j){
 let H=Array.from({length:n},()=>Array(n).fill(false));
 for(let a=0;a<n;a++)for(let b=0;b<a;b++)H[a][b]=H[b][a]=(rnd()>>>29)>0;
 const F=edges.map(()=>vs.map(a=>vs.map(b=>H[a][b]?Number((rnd()>>>19)%9)-4:0)));
 const u=Array.from({length:7},()=>vs.map(()=>Number((rnd()>>>17)%7)-3));
 if(j%5===0)for(const i of [1,2,3,4])u[i].fill(1);
 return {H,F,u};
}
function literal(F,u,ok){
 let s=0,L=[];
 function rec(i,p){
 if(!p)return;
 if(i===7){if(ok(L))s+=p;return;}
 for(const a of vs){let w=u[i][a];L.push(a);for(let j=0;j<10;j++){let [x,y]=edges[j];if(Math.max(x,y)===i)w*=F[j][L[x]][L[y]];}
 rec(i+1,p*w);L.pop();}
 }
 rec(0,1);return s;
}
function deps(F,u){
 let L=vs.map(a=>vs.map(x=>vs.reduce((z,p)=>z+F[6][a][p]*u[P][p]*F[7][p][x],0)));
 let R=vs.map(a=>vs.map(y=>vs.reduce((z,q)=>z+F[8][a][q]*u[Q][q]*F[9][q][y],0)));
 return [L,R];
}
function flatten(F,u,accept){
 const [L,R]=deps(F,u);let s=0;
 for(const a of vs)for(const v of vs)for(const x of vs)for(const y of vs){
  if(!accept(a,x,y))continue;
  let w=0;for(const t of vs)w+=u[U][t]*F[0][a][t]*F[2][t][v]*F[5][y][t];
  s+=w*u[A][a]*u[V][v]*u[X][x]*u[Y][y]*F[1][a][v]*F[3][v][x]*F[4][x][y]*L[a][x]*R[a][y];
 }return s;
}
function pinnedMiddle(F,u,accept){
 const [L,R]=deps(F,u);let s=0;
 for(const x of vs)for(const y of vs)for(const t of vs)for(const v of vs){
  let z=0;for(const a of vs)if(accept(a,x,y))z+=u[A][a]*L[a][x]*R[a][y]*F[0][a][t]*F[1][a][v];
  s+=z*u[U][t]*u[V][v]*u[X][x]*u[Y][y]*F[2][t][v]*F[3][v][x]*F[4][x][y]*F[5][y][t];
 }return s;
}
function lowEndpoint(F,u,allow){
 const [L,R]=deps(F,u);let s=0;
 for(const t of vs)if(allow(t))for(const a of vs)for(const v of vs)for(const y of vs){
  let p=0;for(const x of vs)p+=u[X][x]*F[3][v][x]*F[4][x][y]*L[a][x];
  s+=p*u[U][t]*u[A][a]*u[V][v]*u[Y][y]*F[0][a][t]*F[1][a][v]*F[2][t][v]*F[5][y][t]*R[a][y];
 }return s;
}

function tiny(F,u,aok){
 let s=0;for(const a of vs)if(aok(a))for(const t of vs)for(const v of vs)for(const p of vs)for(const q of vs){
  const outer=u[A][a]*u[U][t]*u[V][v]*u[P][p]*u[Q][q]*F[0][a][t]*F[1][a][v]*F[2][t][v]*F[6][a][p]*F[8][a][q];
  if(!outer)continue;
  let w=0;for(const x of vs)for(const y of vs)w+=u[X][x]*u[Y][y]*F[3][v][x]*F[4][x][y]*F[5][y][t]*F[7][p][x]*F[9][q][y];
  s+=outer*w;
 }return s;
}
function pinY(F,u,yok){
 const [,R]=deps(F,u);let s=0;
 for(const y of vs)if(yok(y))for(const a of vs)for(const v of vs)for(const x of vs)for(const p of vs){
  let w=0;for(const t of vs)w+=u[U][t]*F[0][a][t]*F[2][t][v]*F[5][y][t];
  s+=w*R[a][y]*u[A][a]*u[V][v]*u[X][x]*u[Y][y]*u[P][p]*F[1][a][v]*F[3][v][x]*F[4][x][y]*F[6][a][p]*F[7][p][x];
 }return s;
}
function metas(F,u,H,accept,cap){
 const [L,R]=deps(F,u);let lo=0,hi=0;
 for(const t of vs)for(const v of vs)if(H[t][v]){
  const J=[];for(const x of vs)for(const y of vs)if(H[x][y]&&H[v][x]&&H[y][t])J.push([x,y]);
  let s=0;
  if(J.length<=cap){for(const a of vs)if(H[a][t]&&H[a][v])for(const [x,y] of J)if(accept(a,x,y))
    s+=u[A][a]*u[X][x]*u[Y][y]*F[0][a][t]*F[1][a][v]*F[3][v][x]*F[4][x][y]*F[5][y][t]*L[a][x]*R[a][y];
    lo+=s*u[U][t]*u[V][v]*F[2][t][v];
  }else{
    for(const [x,y] of J){
      let q=0;for(const a of vs)if(accept(a,x,y))q+=u[A][a]*F[0][a][t]*F[1][a][v]*L[a][x]*R[a][y];
      s+=q*u[X][x]*u[Y][y]*F[3][v][x]*F[4][x][y]*F[5][y][t];
    }
    hi+=s*u[U][t]*u[V][v]*F[2][t][v];
  }
 }return [lo,hi];
}
let checks=0,nonzero=0,metaLo=0,metaHi=0;
for(let j=0;j<32;j++){
 const {F,u,H}=instance(j), vv=t=>t<=2, all=(a,x,y)=>true;
 for(let mask=0;mask<8;mask++){
  const ok=(a,x,y)=>(a%2)===(mask&1)&&(x%2)===((mask>>1)&1)&&(y%2)===((mask>>2)&1);
  const want=literal(F,u,L=>ok(L[A],L[X],L[Y]));
  const [lo,hi]=metas(F,u,H,ok,j%12);metaLo+=!!lo;metaHi+=!!hi;
  for(const got of [flatten(F,u,ok),pinnedMiddle(F,u,ok),lo+hi]){if(got!==want)throw Error(JSON.stringify({j,mask,got,want}));checks++;nonzero+=!!got;}
 }
 if(lowEndpoint(F,u,vv)!==literal(F,u,L=>vv(L[U])))throw Error('endpoint');
 for(const [f,role] of [[tiny,A],[pinY,Y]]){const z=literal(F,u,L=>vv(L[role])),p=f(F,u,vv);if(z!==p)throw Error('pin/tiny');checks++;nonzero+=!!p;}
 checks++;
}
console.log(JSON.stringify({checks,nonzero,metaLo,metaHi}));
