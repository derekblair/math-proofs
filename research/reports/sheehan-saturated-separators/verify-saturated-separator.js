"use strict";
function run(n) {
const all=(1<<n)-1, red=Array.from({length:n},(_,i)=>i);
const blue=red.slice(), B0=red.map((i)=>+!!i*(1<<(i-1)) + +(i<n-1)*(1<<(i+1)));
const pair=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const ct={rows:0,total:0,min:1e9,yes:0};
function scan(){
 const A=B0.slice();for(let i=1;i<n;i++){let a=blue[i-1],b=blue[i]; if(A[a]>>b&1)return;A[a]|=1<<b;A[b]|=1<<a;}
 ct.rows++;
 const port=[0,n-1,blue[0],blue[n-1]],ss=[];
 function con(Z){
  let left=all,fringe=1;
  while(fringe){left^=fringe;let n=0;for(let T=fringe;T;T&=T-1)n|=Z[31-Math.clz32(T&-T)];fringe=n&left;}return !left;
 }
 for(let pp=1;pp<4;pp++){
  const a=port[0],b=port[pp],c=port[pp%3+1],d=port[(pp+1)%3+1];if(a===b||c===d){ss.push(0);continue;}
  let J=0,C=A.slice();
  function dfs(u,U){if(!U){if(con(C))J++;return;}for(let T=A[u]&U&~(U!==(1<<b)?1<<b:0);T;T&=T-1){
     const b=T&-T,v=31-Math.clz32(b);C[u]^=b;C[v]^=1<<u;dfs(v,U^b);C[u]^=b;C[v]^=1<<u;
  }}
  dfs(a,all^(1<<a));if(J%2)throw [blue.slice(),port,pp,J];ss.push(J);
 }
 for(let i=0;i<6;i++){
  const [a,b]=pair[i];if(port[a]===port[b])continue;
  const skip=[0,1,2,2,1,0][i],t=ss[(skip+1)%3]+ss[(skip+2)%3];
  if(!t)continue;ct.total++;
  if(t<ct.min){ct.min=t;ct.first=[blue.slice(),[a,b],ss];}
  if(t===2)ct.yes++;
 }
}
function choose(i,mask){
 if(i===n){scan();return;}
 for(let v=0;v<n;v++)if(!(mask>>v&1)&&(!i||Math.abs(v-blue[i-1])!==1)){blue[i]=v;choose(i+1,mask|1<<v);}
}
choose(0,0);return {n,...ct};
}
function fullFixture() {
 const n=15,all=(1<<n)-1;
 const A=Array(n).fill(0);
 function add(a,b){if(A[a]>>b&1||a===b)throw Error("not simple"); A[a]|=1<<b;A[b]|=1<<a;}
 for(let j=0;j<3;j++){
  const k=3+4*j;
  for(let a=k;a<k+4;a++)for(let b=a+1;b<k+4;b++)add(a,b);
  add(j,k);add(j,k+1);add((j+1)%3,k+2);add((j+2)%3,k+3);
 }
 if(A.some(x=>x.toString(2).replace(/0/g,"").length!==4))throw Error("not quartic");
 const B=A.slice();
 function connected(){
  let rem=all,front=1;
  while(front){
   rem^=front;let t=0;
   for(let s=front;s;s&=s-1)t|=B[31-Math.clz32(s&-s)];
   front=t&rem;
  }
  return !rem;
 }
 let h=0,e=0;
 function dfs(v,S,first){
  if(!S){
   if(first>=v || !(A[v]&1))return;
   h++;B[0]^=1<<v;B[v]^=1;
   if(connected())e++;
   B[0]^=1<<v;B[v]^=1;return;
  }
  for(let r=A[v]&S;r;r&=r-1){
   let t=r&-r,w=31-Math.clz32(t);
   B[v]^=t;B[w]^=1<<v;dfs(w,S^t,first===-1?w:first);B[v]^=t;B[w]^=1<<v;
  }
 }
 dfs(0,all^1,-1);
 if(e!==128)throw Error("unexpected exact decomposed count");
 return {vertices:n,ordinaryHamiltonCycles:h,decomposedHamiltonCycles:e,unorderedDecompositions:e/2};
}
const expectedRows=[2,14,90,646,5242,47622,479306];
const expectedTests=[12,76,492,3564,29180,267036,2703980];
const echoes=[];
for(let n=4;n<=10;n++){
 const r=run(n);
 if(r.rows!==expectedRows[n-4]||r.total!==expectedTests[n-4]||r.min!==4||r.yes)throw Error("unreconciled census");
 echoes.push(r);
}
console.log(JSON.stringify({shores:echoes,whole:fullFixture()}));
