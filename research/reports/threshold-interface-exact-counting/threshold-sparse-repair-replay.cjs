'use strict';
const assert=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
function subsets(m,k){let q=[];for(let j=0;j<1<<m;j++)if(pop(j)<=k)q.push(j);return q.sort((a,b)=>pop(a)-pop(b));}
function coords(s,m){return range(m).filter(i=>(s>>i)&1);}
function prodKeys(A){let P=[''];for(let a of A){let Q=[];for(let p of P)for(let x of a)Q.push(p+','+x);P=Q;}return P;}
function cover(l,r,S){let a=l+S,b=r+S,out=[];while(a<b){if(a&1)out.push(a++);if(b&1)out.push(--b);a>>=1;b>>=1;}return out;}
function ancestors(p,S){let a=[];for(let u=p+S;u;u>>=1)a.push(u);return a;}
function sum(r,x,start,n){let s=0n;for(let i=0;i<n;i++)if(x>>i&1)s+=r[start+i];return s;}
function run(n,g,k,centre,top){
 let a=Math.floor(n/2),b=n-a,N=1<<a,Y=1<<b,m=g.length,all=subsets(m,k),small=all.filter(J=>pop(J)<k),boundary=all.filter(J=>pop(J)===k);
 const active=(x,y)=>g.map(v=>v.r[n]+sum(v.r,x,0,a)+sum(v.r,y,a,b)>=0n);
 let beta=range(N).map(x=>centre(x)),scores=g.map(v=>range(Y).map(y=>sum(v.r,y,a,b)));
 let ranks=[],sizes=[],vals=[],anc=[];
 for(let j=0;j<m;j++){let v=[...new Set(scores[j])].sort((x,y)=>x<y?-1:x>y?1:0),map=new Map(v.map((x,i)=>[x,i]));vals.push(v);let S=1;while(S<v.length)S*=2;sizes.push(S);ranks.push(scores[j].map(x=>map.get(x)));anc.push(ranks[j].map(p=>ancestors(p,S)));}
 let query=range(N).map(x=>g.map((v,j)=>{let t=-v.r[n]-sum(v.r,x,0,a),i=0;while(i<vals[j].length&&vals[j][i]<t)i++;return beta[x][j]?cover(0,i,sizes[j]):cover(i,vals[j].length,sizes[j]);}));
 const coeff=range(N).map(x=>{let C=new Map(small.map(J=>[J,BigInt(top(x,beta[x].map((v,j)=>v!==!!(J>>j&1))))]));for(let j=0;j<m;j++)for(let J of small)if(J>>j&1)C.set(J,C.get(J)-C.get(J^(1<<j)));return C;});
 let predicted=0n,rectangles=[],incidences=0,occ=0;
 for(let J of all){
  let I=coords(J,m),D=new Map,Q=new Map;
  for(let y=0;y<Y;y++)for(let key of prodKeys(I.map(j=>anc[j][y]))){if(!D.has(key))D.set(key,[]);D.get(key).push(y);incidences++;}
  for(let x=0;x<N;x++){
   let keys=prodKeys(I.map(j=>query[x][j])),count=0;incidences+=keys.length;
   for(let key of keys)if(D.has(key)){count+=D.get(key).length;if(pop(J)===k){if(!Q.has(key))Q.set(key,[]);Q.get(key).push(x);}}
   if(pop(J)<k)predicted+=coeff[x].get(J)*BigInt(count);
  }
  if(pop(J)===k)for(let [key,L]of Q){let R=D.get(key);rectangles.push([L,R]);occ+=L.length*R.length;}
 }
 // The literal Boolean sparse product support, only for small audit fixtures.
 let H=range(N).map(()=>new Set);for(let [L,R]of rectangles)for(let x of L)for(let y of R)H[x].add(y);
 let totalHigh=H.reduce((s,V)=>s+V.size,0),actualHigh=0n,repair=0n,weighted=0n,ovChecks=0,exact=0n;
 for(let x=0;x<N;x++){
  let data=[];for(let y of H[x]){let G=active(x,y),D=G.map((z,j)=>z!==beta[x][j]);data.push(D);actualHigh+=BigInt(top(x,G));for(let J of small)if(coords(J,m).every(j=>D[j]))repair+=coeff[x].get(J);}
  for(let sign of [1n,-1n])for(let bit=0;bit<=k;bit++){let Jset=small.filter(J=>coeff[x].get(J)*sign>=0n&&((coeff[x].get(J)*sign>>BigInt(bit))&1n)===1n),ct=0n;for(let J of Jset)for(let D of data){ovChecks++;if(coords(J,m).every(j=>D[j]))ct++;}weighted+=sign*(1n<<BigInt(bit))*ct;}
  for(let y=0;y<Y;y++){let G=active(x,y),D=G.map((z,j)=>z!==beta[x][j]),hi=D.filter(Boolean).length>=k;assert(hi===H[x].has(y),'high set');let f=BigInt(top(x,G));exact+=f;if(!hi){let p=0n;for(let J of small)if(coords(J,m).every(j=>D[j]))p+=coeff[x].get(J);assert(p===f,'low exact polynomial');}}
 }
 assert(repair===weighted,'fixed-row signed OV');assert(predicted+actualHigh-weighted===exact,'exact total');
 return {exact:String(exact),high:totalHigh,incidences,rectangles:rectangles.length,occurrences:occ,ovChecks,F:small.length};
}
let seed=191891,rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;},stats={fixtures:0,assignments:0,high:0,incidences:0,rectangles:0,occurrences:0,ovChecks:0,F:0},samples=[];
function check(n,g,k,c,t){let r=run(n,g,k,c,t);stats.fixtures++;stats.assignments+=2**n;for(let key of ['high','incidences','rectangles','occurrences','ovChecks','F'])stats[key]+=r[key];return r;}
for(let n=4;n<=9;n++)for(let rep=0;rep<22;rep++){
 let m=3+rnd(6),g=range(m).map(()=>({r:range(n+1).map(()=>BigInt(rnd(9)-4)),w:BigInt(rnd(13)-6)}));if(rep%4===0)g[0].r=range(n+1).map(()=>0n);
 let c=x=>range(m).map(i=>!!((x>>(i%Math.floor(n/2)))&1) !== !!(i%2)),t=(x,G)=> rep%3===0?Number((G.filter(Boolean).length+x)%3===1):Number(G.reduce((s,v,i)=>s+(v?g[i].w:0n),BigInt(x%5-2))>=0n);
 for(let k=1;k<=3;k++)check(n,g,k,c,t);
}
for(let n of [10,12,14]){
 let g=range(8).map((_,i)=>({r:range(n+1).map(j=>j===0?-64n:j===1?-128n:j===Math.floor(n/2)+i%(n-Math.floor(n/2))?1n:j===n?0n:0n),w:BigInt(i-3)}));
 let r=check(n,g,3,x=>range(g.length).map(()=>false),(x,G)=>Number(G.reduce((s,v,i)=>s+(v?g[i].w:0n),BigInt(x%5-2))>=0n));samples.push({n,...r});
}
console.log(JSON.stringify({stats,samples}));
