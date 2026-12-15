"use strict";
function verify(){
 const n=8,V=Array.from({length:n},(_,i)=>i),E=[];
 const bit=i=>1n<<BigInt(i),pr=(a,b)=>8*Math.min(a,b)+Math.max(a,b);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 function combinations(A,k){
  if(!k)return [[]];
  if(A.length<k)return [];
  let [x,...t]=A;return [...combinations(t,k-1).map(a=>[x,...a]),...combinations(t,k)];
 }
 const P=combinations(E,4).filter(M=>new Set(M.flat()).size===8),
 key=M=>M.map(([x,y])=>pr(x,y)).sort((a,b)=>a-b).join(','),
 Mi=new Map(P.map((m,i)=>[key(m),i]));
 const p=Mi.get(key([[0,1],[2,3],[4,5],[6,7]]));
 const q=Mi.get(key([[0,7],[1,2],[3,4],[5,6]]));
 const Pp=P.map(M=>{const z=[];for(const [a,b] of M){z[a]=b;z[b]=a;}return z;});
 function conn(f,g){
  let x=0,k=0;
  do{x=f[g[x]];k++;}while(x);
  return k===4;
 }
 const rows=Pp.map(f=>Pp.reduce((v,g,i)=>conn(f,g)?v|bit(i):v,0n));
 const affine=(x,y)=>{
  const pivots=new Map();
  for(let j=0;j<105;j++){
   if(rows[y]&bit(j))continue;let r=rows[j];
   while(r){const k=r.toString(2).length-1;if(!pivots.has(k)){pivots.set(k,[r,bit(j)]);break;}r^=pivots.get(k)[0];}
  }
  // Construct representations using raw compatible rows, independent of pivot elimination.
  const S=new Map([[rows[x],bit(x)]]);
  for(let j=0;j<105;j++)if(!(rows[y]&bit(j)))for(const [v,z] of [...S])if(!S.has(v^rows[j]))S.set(v^rows[j],z^bit(j));
  if(S.size!==2**pivots.size)throw Error('profile dimension mismatch');
  return S;
 };
 const A=affine(p,q),B=affine(q,p);
 function par(x){let s=0;while(x){x&=x-1n;s^=1;}return s;}
 function sig(M){
  const parse=pairs=>{
   const label=pairs.flat().sort((x,y)=>x-y),a=label[0],mate=pairs.find(e=>e.includes(a)).find(x=>x!==a);
   return [label.reduce((m,x)=>m|1<<x,0),1<<(label.indexOf(mate)-1)];
  };
  return [1,2,3].map(i=>[parse([M[0],M[i]]),parse(M.filter((_,j)=>j!==0&&j!==i))]);
 }
 const splits=P.map(sig);
 const odd=v=>P.flatMap((_,i)=>v&bit(i)?[i]:[]);
 let pairs=0,rejections=0,minBlock=999,haveNine=0;
 for(const [y,rep] of B){
  const ban=new Uint8Array(256);
  for(const m of odd(y))for(const split of splits[m]) for(const [S,T] of split)ban[S]|=T;
  for(const x of A.keys()){
   if(!par(x&rep))continue;
   pairs++;
   let blocked=0,clauses=[];
   for(const m of odd(x)){
    const terms=splits[m].map(split=>split.filter(([S,T])=>(ban[S]|T)===7).map(([S])=>bit(S)));
    if(!terms.some(x=>!x.length)){blocked++;clauses.push(terms.map(T=>T.reduce((a,b)=>a|b,0n)));}
   }
   if(blocked)rejections++;
   minBlock=Math.min(minBlock,blocked);
   function solve(mask,n){
    const branch=clauses.find(L=>!L.some(T=>(T&mask)===T));
    if(!branch)return true;
    for(const T of branch){let k=T&~mask,nc=0;while(k){nc++;k&=k-1n;}if(nc<=n&&solve(mask|T,n-nc))return true;}return false;
   }
   if(solve(0n,9))haveNine++;
  }
 }
 return {matchings:P.length,A:A.size,B:B.size,pairs,rejections,minBlock,haveNine};
}
const result=verify();
if(JSON.stringify(result)!=='{"matchings":105,"A":128,"B":128,"pairs":8256,"rejections":8256,"minBlock":16,"haveNine":0}')throw Error('changed support table');
console.log(JSON.stringify(result));

