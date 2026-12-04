'use strict';
const assert=require('node:assert/strict');
const L=[1n,0n,1n,1n], R=[1n,1n,0n,1n],I=[1n,0n,0n,1n],J=[0n,1n,1n,0n];
const tr=([a,b,c,d])=>[a,c,b,d],mul=([a,b,c,d],[w,x,y,z])=>[a*w+b*y,a*x+b*z,c*w+d*y,c*x+d*z];
const det=([a,b,c,d])=>a*d-b*c;
const bv=([a,b,c,d],[x,y])=>[a*x+b*y,c*x+d*y];
const dot=([a,b],[x,y])=>a*x+b*y,sg=x=>x>0n?1:x<0n?-1:0;
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function code([x,y]){
 assert(x>0n&&y>0n);const s=[];
 while(x!==y)if(x<y){s.push(0);y-=x;}else{s.push(2);x-=y;}
 return s;
}
function norm(M){
 let [a,b,c,d]=M;const ds=[];
 assert(M.every(x=>x>=0n)&&det(M)!==0n);
 for(;;){
  if(a>=c&&b>=d){ds.push(2);a-=c;b-=d;}
  else if(c>=a&&d>=b){ds.push(0);c-=a;d-=b;}
  else break;
 }
 const abs=det(M)<0n?-det(M):det(M);
 assert([a,b,c,d].every(v=>v<=2n*abs));
 return [[a,b,c,d],ds];
}
function factor(M){
 const d=det(M);assert(d===1n||d===-1n);
 const [A,ds]=norm(M);
 assert(eq(A,d===1n?I:J));return {ds,flip:Number(d===-1n)};
}
function dag(){
 const chars=[1],next=[0],long=[0];let max=0;
 function cons(c,i){const j=chars.length;chars.push(c);next.push(i);long.push(long[i]+1);max=Math.max(max,long[j]);return j;}
 const prepend=(ds,k)=>ds.reduceRight((i,c)=>cons(c,i),k);
 return {chars,next,prepend,nodes:()=>chars.length,rank:()=>{
    let r=Int32Array.from(chars),p=Int32Array.from(next);
    const n=r.length;let k=3;
    const ord=new Int32Array(n),a=new Int32Array(n),b=new Int32Array(n);
    for(let i=0;i<n;i++)ord[i]=i;
    function radix(src,dst,f){
      const C=new Int32Array(k);
      for(let i=0;i<n;i++)C[f(src[i])]++;
      let sum=0;for(let i=0;i<k;i++){const u=C[i];C[i]=sum;sum+=u;}
      for(let i=0;i<n;i++){const u=src[i];dst[C[f(u)]++]=u;}
    }
    for(let len=1;len<=max;len*=2){
      radix(ord,a,i=>r[p[i]]);radix(a,b,i=>r[i]);
      let z=-1,x=-1,y=-1;
      const nr=new Int32Array(n),np=new Int32Array(n);
      for(const i of b){
        if(r[i]!==x||r[p[i]]!==y){z++;x=r[i];y=r[p[i]];}
        nr[i]=z;np[i]=p[p[i]];
      }
      r=nr;p=np;k=z+1;
    }
    return r;
 }};
}
function stream(D){
 const memo=new Map();
 const first=D.chars,next=D.next;
 const dig=c=>c===0?L:R;
 function positive(M,node){
   if(!det(M))return D.prepend(code(bv(M,[1n,1n])),0);
   let end,frames=[];
   for(;;){
     const [Z,ds]=norm(M),key=Z.join(",")+'|'+node;
     frames.push([key,ds]);
     if(memo.has(key)){end=memo.get(key);break;}
     if(node===0){end=D.prepend(code(bv(Z,[1n,1n])),0);break;}
     M=mul(Z,dig(first[node]));node=next[node];
   }
   for(let i=frames.length-1;i>=0;i--){
     const [key,ds]=frames[i];memo.set(key,end);end=D.prepend(ds,end);
   }
   return end;
 }
 const rowSign=(a,b)=>a>=0n&&b>=0n?Number(a!==0n||b!==0n):a<=0n&&b<=0n?-1:null;
 function form(H,node){
   for(;;){
    let [a,b,c,d]=H, k=node===0?sg(a+b):rowSign(a,b), t=node===0?sg(c+d):rowSign(c,d);
    if(k!==null&&t!==null){
      if(k===0)return {constant:t};
      if(t===0||k===t)return {constant:k};
      if(node===0)return {dir:k, threshold:D.prepend(code([-(c+d)*BigInt(k),(a+b)*BigInt(k)]),0)};
      const h=BigInt(k);
      return {dir:k,threshold:positive([-h*c,-h*d,h*a,h*b],node)};
    }
    H=mul(H,dig(first[node]));node=next[node];
   }
 }
 return {form,records:()=>memo.size};
}
function solve(types,word,lc,rc,tests){
 const n=word.length,D=dag(),S=stream(D);
 const rep=A=>det(A)===0n?{ds:code([A[0],A[2]]),reset:true,flip:0}:factor(A);
 const Ls=types.map(A=>rep(tr(A))),Rs=types.map(rep);
 const left=[[D.prepend(code(lc),0),D.prepend(code([...lc].reverse()),0)]],
       right=Array(n+1);
 const cs=(ss,x)=>x?ss.map(c=>2-c):ss;
 for(let i=0;i<n;i++){
   const f=Ls[word[i]],p=left[i];left.push([0,1].map(x=>D.prepend(cs(f.ds,x),f.reset?0:p[x^f.flip])));
 }
 right[n]=[D.prepend(code(rc),0),D.prepend(code([...rc].reverse()),0)];
 for(let i=n-1;i>=0;i--){
   const f=Rs[word[i]],p=right[i+1];right[i]=[0,1].map(x=>D.prepend(cs(f.ds,x),f.reset?0:p[x^f.flip]));
 }
 const reps=tests.map(({i,j,M})=>({a:left[i][0],...S.form(M,right[j][0])}));
 const r=D.rank();
 return {signs:reps.map(x=>x.constant??x.dir*Math.sign(r[x.a]-r[x.threshold])),nodes:D.nodes(),records:S.records()};
}
function ext(P,pos,goal=()=>true){
 const d=[0n,0n,0n,0n],path=[];const F=(1<<P.length)-1;
 function go(s){
  if(s===F){if(goal(path))d[2*Number(path[0]===pos[0])+Number(path.at(-1)===pos[1])]++;return;}
  for(let i=0;i<P.length;i++)if(!(s>>i&1)&&(P[i]&s)===P[i]){
   path.push(i);go(s|(1<<i));path.pop();
  }
 }
 go(0);return d;
}
const block=[
 {P:[0,0,3,1],m:[0,2]},
 {P:[0,0,3,1],m:[1,3]},
 {P:[0,0,3,1],m:[0,3]},
 {P:[0,0,0,7,15,0,31,15],m:[0,7]}
];
const W=[1n,1n,1n,2n];
block.forEach(t=>{t.D=ext(t.P,t.m);t.S=mul(t.D,W);const k=t.S.reduce(gcd);t.T=t.S.map(x=>x/k);});
assert.deepEqual(block.map(t=>t.D),[[1n,1n,1n,2n],[2n,1n,1n,1n],[1n,1n,2n,1n],[72n,30n,30n,12n]]);
assert.deepEqual(block.map(t=>det(t.T)),[1n,1n,-1n,-1n]);
const C=block[3],F=ext(C.P,C.m,path=>path.indexOf(4)<path.indexOf(5));
assert.deepEqual(F,[24n,8n,12n,4n]);assert.notDeepEqual(mul(block[0].T,block[1].T),mul(block[1].T,block[0].T));
const ev=block.map(t=>{
 const pairs=[];
 for(let i=0;i<t.P.length;i++)for(let j=i+1;j<t.P.length;j++)if(!(t.P[j]>>i&1)){
   const F=ext(t.P,t.m,w=>w.indexOf(i)<w.indexOf(j)),G=mul(F,W);
   for(const [K,h] of [[3n,1n],[3n,2n],[2n,1n]])pairs.push(G.map((x,k)=>K*x-h*t.S[k]));
 }
 const B=mul(t.D,[0n,0n,0n,1n]);pairs.push(B.map((x,k)=>3n*x-t.S[k]));
 return pairs;
});
let tested=0, signs=0,ties=0,nodes=0,memos=0,longest=0;
let z=0x51ca8912;const rnd=n=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return (z>>>12)%n;};
const types=block.map(t=>t.T),cap=[2n,3n],rc=[1n,1n];
function verify(word,lc,generic=0){
 const n=word.length,ls=[lc],rs=Array(n+1);
 rs[n]=rc;
 for(let i=n-1;i>=0;i--)rs[i]=bv(types[word[i]],rs[i+1]);
 for(let i=0;i<n;i++)ls.push(bv(tr(types[word[i]]),ls[i]));
 const tes=[];
 for(let i=0;i<n;i++)for(const M of ev[word[i]])tes.push({i,j:i+1,M});
 for(let k=0;k<generic;k++){let i=rnd(n+1),j=rnd(n+1);tes.push({i,j,M:Array.from({length:4},()=>BigInt(rnd(31)-15))});}
 const x=solve(types,word,lc,rc,tes);
 for(let k=0;k<tes.length;k++){
  const {i,j,M}=tes[k],rhs=sg(dot(ls[i],bv(M,rs[j])));
  assert.equal(x.signs[k]||0,rhs);if(!rhs)ties++;signs++;
 }
 tested++;nodes+=x.nodes;memos+=x.records;longest=Math.max(longest,n);
}
for(let n=1;n<=5;n++)for(let k=0;k<4**n;k++)verify(Array.from({length:n},(_,i)=>k>>(2*i)&3),cap,16);
for(let k=0;k<450;k++){const n=8+rnd(16);verify(Array.from({length:n},()=>rnd(4)),[BigInt(1+rnd(23)),BigInt(1+rnd(23))],20);}
for(const n of [50,100,250,600,1300,3500]){
 const w=Array.from({length:n},()=>rnd(4));verify(w,cap,40);
}
let centerCases=0;
for(let m=0;m<=14;m++)for(let n=0;n<=14;n++){
 const w=[...Array(m).fill(0),3,...Array(n).fill(0)];
 const a=solve(types,w,cap,rc,[{i:m,j:m+1,M:mul(F.map((v,k)=>3n*v-C.D[k]),W)}]);
 assert.equal(a.signs[0]||0,Math.sign(m-n));centerCases++;
}
console.log(JSON.stringify({tested,signs,ties,nodes,memos,longest,centerCases}));


function literal(m,n){
 const end={P:[0,0],m:[0,1]};
 const w=[end,...Array(m).fill(block[0]),C,...Array(n).fill(block[0]),end];
 let before=-1, offset=0, x=-1,y=-1;
 const P=[];
 for(const t of w){
   if(t===C){x=offset+4;y=offset+5;}
   const pre=(1n<<BigInt(offset))-1n;
   for(let j=0;j<t.P.length;j++){
     let d=pre|(BigInt(t.P[j])<<BigInt(offset));
     if(before>=0&&j===t.m[0])d^=1n<<BigInt(before);
     P.push(d);
   }
   before=offset+t.m[1];offset+=t.P.length;
 }
 const X=1n<<BigInt(x);
 let T=new Map([[0n,[1n,0n]]]);
 for(let i=0;i<P.length;i++){
  const N=new Map();
  for(const [mask,[cnt,good]] of T)for(let j=0;j<P.length;j++){
   const b=1n<<BigInt(j);
   if(mask&b||(P[j]&mask)!==P[j])continue;
   const nx=mask|b,h=N.get(nx)??[0n,0n];h[0]+=cnt;h[1]+=good+(j===y&&mask&X?cnt:0n);N.set(nx,h);
  } T=N;
 }
 const [Z,E]=T.get((1n<<BigInt(P.length))-1n);
 assert(E*3n<=2n*Z);assert.equal(sg(E*3n-Z),Math.sign(m-n));
 return [Z,E];
}
let literals=0;
for(let m=0;m<=4;m++)for(let n=0;n<=4;n++){literal(m,n);literals++;}
console.log(JSON.stringify({literals,base:literal(0,0).map(String)}));

let resets=0,resetSigns=0;
const extraT=[...types,[8n,12n,4n,6n]];
for(let k=0;k<100;k++){
 const n=2+rnd(24),w=Array.from({length:n},()=>rnd(5));w[rnd(n)]=4;
 const ls=[cap],rs=Array(n+1);rs[n]=rc;
 for(let i=n-1;i>=0;i--)rs[i]=bv(extraT[w[i]],rs[i+1]);
 for(let i=0;i<n;i++)ls.push(bv(tr(extraT[w[i]]),ls[i]));
 const tests=Array.from({length:75},()=>({i:rnd(n+1),j:rnd(n+1),M:Array.from({length:4},()=>BigInt(rnd(21)-10))}));
 const r=solve(extraT,w,cap,rc,tests);
 for(let j=0;j<tests.length;j++){const {i,j:q,M}=tests[j];
   assert.equal(r.signs[j]||0,sg(dot(ls[i],bv(M,rs[q]))));resetSigns++;}
 resets++;
}
console.log(JSON.stringify({resets,resetSigns}));
