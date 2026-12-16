'use strict';
const assert=require('node:assert/strict');
let seed=0x218009d1;function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
const range=n=>Array.from({length:n},(_,i)=>i);
const P8={k:8,p:[3,0,5],c:[1,6,4,2,7]};
const P18={k:18,p:[7,12,3,17,10,5,13,0,16,6,2,14,9],c:[15,11,1,8,4]};
const mkkey=(a,b)=>a<b?a+','+b:b+','+a;
function cycleEdges(c){return c.map((v,i)=>[v,c[(i+1)%c.length]]);}
function pathEdges(c){return c.slice(1).map((v,i)=>[c[i],v]);}
function adjacency(n,E){const A=Array.from({length:n},()=>[]),K=new Set();for(let [a,b] of E){assert(a!==b&&a>=0&&a<n&&b>=0&&b<n);assert(!K.has(mkkey(a,b)));K.add(mkkey(a,b));A[a].push(b);A[b].push(a);}return A;}
function components(A,deleted){let n=A.length,seen=new Set(deleted),out=[];for(let v=0;v<n;v++)if(!seen.has(v)){let q=[v];seen.add(v);for(let i=0;i<q.length;i++)for(let w of A[q[i]])if(!seen.has(w)){seen.add(w);q.push(w);}out.push(q);}return out;}
function* cuts(n){yield [];for(let i=0;i<n;i++){yield [i];for(let j=i+1;j<n;j++){yield [i,j];for(let k=j+1;k<n;k++)yield [i,j,k];}}}
function check4(A){let c=0;for(let S of cuts(A.length)){assert.equal(components(A,S).length,1);c++;}return c;}
function girth(A){let g=Infinity;for(let root=0;root<A.length;root++){let d=Array(A.length).fill(-1),p=Array(A.length).fill(-1),q=[root];d[root]=0;for(let i=0;i<q.length;i++){let v=q[i];for(let u of A[v])if(d[u]<0){d[u]=d[v]+1;p[u]=v;q.push(u);}else if(p[v]!==u)g=Math.min(g,d[u]+d[v]+1);}}return g;}
function patchTrace(P,C,k){let next=Array(k);for(let [v,w] of pathEdges(P))next[v]=w-1;next[P.at(-1)]=-2;for(let [v,w] of cycleEdges(C))next[v]=w-1;let seen=new Set(),paths=[];for(let [start,end] of [[P[0]-1,-1],[k-1,-2]]){let v=start,path=[];while(v>=0){assert(!seen.has(v));seen.add(v);path.push(v);v=next[v];}assert.equal(v,end);paths.push(path);}assert.equal(seen.size,k);return paths;}
function patchCheck(P){let {k,p,c}=P,E=[...pathEdges(range(k)),...pathEdges(p),...cycleEdges(c)],A=adjacency(k,E),ports=[0,k-1,p[0],p.at(-1)];assert.equal(new Set(ports).size,4);for(let v=0;v<k;v++)assert.equal(A[v].length,ports.includes(v)?3:4);let traces=[];for(let m=0;m<4;m++)traces.push(patchTrace(m&1?p.slice().reverse():p,m&2?c.slice().reverse():c,k));let cases=0;for(let D of cuts(k)){for(let C of components(A,D))assert(C.filter(v=>ports.includes(v)).length>=4-D.length);cases++;}return{girth:girth(A),cases,traces};}
function succ(cycles,n,mask=0){let b=Array(n);cycles.forEach((c,i)=>{let d=(mask>>i&1)?c.length-1:1;c.forEach((v,j)=>b[v]=c[(j+d)%c.length]);});assert(b.every(v=>v!==undefined));return b;}
function sigma(G,mask){let n=G.r.length,r=succ([G.r],n),inv=Array(n);r.forEach((v,i)=>inv[v]=i);let b=succ(G.b,n,mask);return b.map(v=>inv[v]);}
function permutationCycles(p){let seen=new Set(),cs=[];for(let i=0;i<p.length;i++)if(!seen.has(i)){let c=[],v=i;while(!seen.has(v)){seen.add(v);c.push(v);v=p[v];}assert(v===i);cs.push(c);}return cs;}
function checkAll(G,expected=1){let n=G.r.length,norient=2**G.b.length;for(let m=0;m<norient;m++){let s=sigma(G,m),cs=permutationCycles(s);assert.equal(cs.length,expected);if(expected===1)assert.equal(cs[0].length,n);}return norient;}
function validate(G){let n=G.r.length;assert.equal(new Set(G.r).size,n);assert.equal(G.b.flat().length,n);assert.equal(new Set(G.b.flat()).size,n);assert(G.b.every(c=>c.length%2===1));let E=[...cycleEdges(G.r),...G.b.flatMap(cycleEdges)],A=adjacency(n,E);assert(A.every(a=>a.length===4));if(G.alt){assert.equal(new Set(G.alt).size,n);assert.equal(G.alt.length,n);assert(cycleEdges(G.alt).every(([u,v])=>A[u].includes(v)));assert.notDeepEqual(new Set(cycleEdges(G.alt).map(([a,b])=>mkkey(a,b))),new Set(cycleEdges(G.r).map(([a,b])=>mkkey(a,b))));}return{A,E};}
function expand(G,v,P){let n=G.r.length,oldTo=x=>x<v?x:x-1,start=n-1,f=x=>start+x;
 const replace=(a,block)=>a.flatMap(x=>x===v?block.map(f):[oldTo(x)]);
 let r=replace(G.r,range(P.k)),b=G.b.map(c=>replace(c,P.p));b.push(P.c.map(f));
 let alt=null;
 if(G.alt){let j=G.alt.indexOf(v),k=G.r.indexOf(v),ap=G.alt[(j+G.alt.length-1)%G.alt.length],an=G.alt[(j+1)%G.alt.length],rp=G.r[(k+G.r.length-1)%G.r.length],rn=G.r[(k+1)%G.r.length];
 if(ap===rp&&an===rn)alt=replace(G.alt,range(P.k));else if(ap===rn&&an===rp)alt=replace(G.alt,range(P.k).reverse());}
 return{r,b,alt};
}
function findAlt(G){const {A}=validate(G),n=A.length,target=mkkey(G.r[0],G.r[1]);let path=[0],seen=new Set([0]);function dfs(){let u=path.at(-1);if(path.length===n)return A[u].includes(0)&&mkkey(u,0)!==target;if(path.length===1){}for(let v of A[u])if(!seen.has(v)&&mkkey(u,v)!==target){seen.add(v);path.push(v);if(dfs())return true;path.pop();seen.delete(v);}return false;}assert(dfs());return path.slice();}
function shortCycles(A,max){let out=[];for(let root=0;root<A.length;root++){function dfs(path,seen){let u=path.at(-1);if(path.length>=3&&A[u].includes(root)&&path[1]<u)out.push(path.slice());if(path.length===max)return;for(let v of A[u])if(v>root&&!seen.has(v)){seen.add(v);path.push(v);dfs(path,seen);path.pop();seen.delete(v);}}dfs([root],new Set([root]));}return out;}
// Random small-prime voltage witnesses; the unbounded existence argument uses signed powers.
function cover(G,p){let n=G.r.length,{A,E}=validate(G),oldG=girth(A),short=shortCycles(A,oldG),alt=G.alt??findAlt(G),good=null,attempts=0,cc=0;
 const sigmas=[];for(let m=0;m<2**G.b.length;m++)sigmas.push({s:sigma(G,m),b:succ(G.b,n,m)});
 const mod=x=>((x%p)+p)%p;
 for(let t=0;t<100000;t++){attempts++;const W=new Map(E.map(([a,b])=>[mkkey(a,b),rnd()%p]));const w=(a,b)=>a<b?W.get(mkkey(a,b)):-W.get(mkkey(a,b));
 const net=c=>mod(cycleEdges(c).reduce((z,[a,b])=>z+w(a,b),0));
 if([G.r,...G.b,alt,...short].some(c=>!net(c)))continue;
 if(sigmas.some(({s,b})=>permutationCycles(s).some(c=>!mod(c.reduce((z,v)=>z+w(v,b[v])+w(b[v],s[v]),0)))))continue;
 let all=true,checks=0;for(let S of cuts(n)){const D=new Set(S),start=range(n).find(v=>!D.has(v)),pot=new Map([[start,0]]),q=[start];let nonzero=false;for(let i=0;i<q.length;i++){let v=q[i];for(let u of A[v])if(!D.has(u)){let x=mod(pot.get(v)+w(v,u));if(pot.has(u)){if(x!==pot.get(u))nonzero=true;}else{pot.set(u,x);q.push(u);}}}checks++;if(!nonzero||pot.size!==n-S.length){all=false;break;}}if(!all)continue;cc=checks;
 function liftCycle(c){let seq=[],sheet=0;for(let i=0;i<p*c.length;i++){let a=c[i%c.length],b=c[(i+1)%c.length];seq.push(p*a+sheet);sheet=mod(sheet+w(a,b));}assert.equal(sheet,0);assert.equal(new Set(seq).size,p*c.length);return seq;}
 const H={r:liftCycle(G.r),b:G.b.map(liftCycle),alt:liftCycle(alt)};const Hdata=validate(H),newG=girth(Hdata.A);assert(newG>oldG);const orientations=checkAll(H);good={p,n:n*p,oldG,newG,short:short.length,attempts,cutChecks:cc,orientations,voltage:E.map(([a,b])=>[a,b,w(a,b)])};break;
 }assert(good);return good;
}
const a=patchCheck(P8),b=patchCheck(P18);
let G={r:range(10),b:[[0,2,4,6,8],[1,3,5,7,9]],alt:[0,2,1,3,4,5,6,7,8,9]};
let allOrient=0,cutChecks=0,checkRows=[];
for(let t=0;t<=7;t++){const {A}=validate(G);let q=checkAll(G),c=check4(A);allOrient+=q;cutChecks+=c;checkRows.push({n:G.r.length,k:G.b.length,q,c});if(t<7){let v=G.r[6];if(t>0)v=G.r.at(-2);G=expand(G,v,P8);assert(G.alt);}}
let J={r:range(20),b:[[5,18,13,7,2,15,10],[6,0,14,4,8,19,11,3,17,9,1,12,16]]};J.alt=findAlt(J);let high=[];
for(let t=0;t<=3;t++){let {A}=validate(J);assert(girth(A)>=5);let q=checkAll(J),c=check4(A);high.push({n:J.r.length,k:J.b.length,girth:girth(A),q,c});if(t<3){let v=J.r.find((v,i)=>{let j=J.alt.indexOf(v);let a=J.alt[(j+J.alt.length-1)%J.alt.length],b=J.alt[(j+1)%J.alt.length],x=J.r[(i+J.r.length-1)%J.r.length],y=J.r[(i+1)%J.r.length];return (a===x&&b===y)||(a===y&&b===x);});J=expand(J,v,P18);assert(J.alt);}}
const seedG={r:range(20),b:[[5,18,13,7,2,15,10],[6,0,14,4,8,19,11,3,17,9,1,12,16]]};seedG.alt=findAlt(seedG);
const lift=cover(seedG,17);
console.log(JSON.stringify({patch8:a,patch18:b,allOrient,cutChecks,checkRows,high,lift},null,2));