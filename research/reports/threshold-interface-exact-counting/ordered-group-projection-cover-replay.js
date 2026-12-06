'use strict';
// Exact comparison and record-cover replays; no partition-tree asymptotics.
let seed=222012091;const rng=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;};
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const value=()=>BigInt(rng(13)-6);
const lex=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]<b[i]?-1:1;return 0;};
let vectorCases=0,triples=0,vecTrue=0,rankCases=0,recordPairs=0,certifiedPairs=0,literalPairs=0,exceptionRecords=0;
for(let round=0;round<130;round++){
 const size=2+rng(6), dim=1+rng(12), S=1n<<BigInt(40+rng(120));
 const V=()=>seq(dim,()=>value()*S+value()), A=seq(size,()=>seq(size,V)), B=seq(size,()=>seq(size,V)), C=seq(size,()=>seq(size,V));
 for(let i=0;i<size;i++)for(let j=0;j<size;j++)if(rng(2)===0){const k=rng(size);C[i][j]=A[i][k].map((a,h)=>a+B[k][j][h]);}
 for(let i=0;i<size;i++)for(let j=0;j<size;j++){
  let le=0,lt=0,target=0;for(let k=0;k<size;k++){
   const E=A[i][k].map((a,h)=>a+B[k][j][h]-C[i][j][h]),zero=E.map(()=>0n);
   if(E.every(x=>x===0n))target++;
   const q=lex(E,zero);le+=+(q<=0);lt+=+(q<0);
   const p=rng(size), left=A[i][k].map((a,h)=>a-A[i][p][h]),right=B[p][j].map((b,h)=>b-B[k][j][h]);
   if(lex(left,right)!==lex(A[i][k].map((a,h)=>a+B[k][j][h]),A[i][p].map((a,h)=>a+B[p][j][h])))throw Error('ordered-group Fredman');
   triples++;
  }
  if(le-lt!==target)throw Error('vector equality');vecTrue+=target;
 }
 vectorCases++;
}
for(let trial=0;trial<115;trial++){
 const X=2+rng(14),Y=2+rng(14),q=1+rng(3),m=2+rng(11);
 const xp=seq(X,()=>seq(q,value)),yp=seq(Y,()=>seq(q,value));
 const split=p=>{const M=new Map();for(const v of p){const key=v.map(x=>x>=0n?1:0).join('');if(!M.has(key))M.set(key,[]);M.get(key).push(v);}return [...M.values()]};
 const xcell=split(xp),ycell=split(yp),xf=xcell.flat(),yf=ycell.flat();
 const side=k=>seq(k,()=>seq(m,()=>({a:seq(q,value),b:value(),w:value(),strict:Boolean(rng(2))})));
 const R=side(X),L=side(Y),T=value()*6n;
 const dot=(a,b)=>a.reduce((s,v,j)=>s+v*b[j],0n);
 const sign=(g,v)=>g.strict?v>0n:v>=0n;
 const evalSide=(list,pt)=>list.reduce((s,g)=>s+(sign(g,g.b+dot(g.a,pt))?g.w:0n),0n);
 const records=(fixed,cells)=>{
  const out=[];
  for(let i=0;i<fixed.length;i++){
   let from=0;
   for(const group of cells){
    const box=seq(q,j=>group.reduce(([lo,hi],p)=>[p[j]<lo?p[j]:lo,p[j]>hi?p[j]:hi],[group[0][j],group[0][j]]));
    const amb=fixed[i].some(g=>{
      let lo=g.b,hi=g.b;
      for(let t=0;t<q;t++){const [l,u]=box[t].map(x=>x*g.a[t]);lo+=l<u?l:u;hi+=l<u?u:l;}
      return sign(g,lo)!==sign(g,hi);
    });
    if(!amb)out.push([i,from,from+group.length-1,evalSide(fixed[i],group[0])]);
    else for(let j=0;j<group.length;j++){out.push([i,from+j,from+j,evalSide(fixed[i],group[j])]);exceptionRecords++;}
    from+=group.length;
   }
  }
  return out;
 };
 const LR=records(R,ycell),RR=records(L,xcell), seen=new Set();let ans=0,naive=0;
 for(const [i,a,b,u] of LR)for(const [j,c,d,v] of RR){
  recordPairs++;
  const direct=i>=c&&i<=d&&j>=a&&j<=b&&u+v>=T;
  const dom=[BigInt(i),-BigInt(i),BigInt(a),-BigInt(b),-u].every((x,h)=>x<=[BigInt(d),-BigInt(c),BigInt(j),-BigInt(j),v-T][h]);
  if(dom!==direct)throw Error('five-coordinate match');
  if(i>=c&&i<=d&&j>=a&&j<=b){const key=i*Y+j;if(seen.has(key))throw Error('duplicate coverage');seen.add(key);certifiedPairs++;}
  if(dom)ans++;
 }
 for(let i=0;i<X;i++)for(let j=0;j<Y;j++){naive+=+(evalSide(R[i],yf[j])+evalSide(L[j],xf[i])>=T);literalPairs++;}
 if(seen.size!==X*Y||ans!==naive)throw Error('record cover/count mismatch');
 rankCases++;
}
console.log(JSON.stringify({vectorCases,triples,vecTrue,rankCases,recordPairs,certifiedPairs,literalPairs,exceptionRecords}));