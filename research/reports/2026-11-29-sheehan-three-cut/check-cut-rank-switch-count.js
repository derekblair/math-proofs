'use strict';
// Direct literal-column enumeration versus cut-local representative DP.
let seed=173896,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
const basis=(vs,d)=>{const p=Array(d).fill(0);for(let x of vs)for(let i=d-1;i>=0&&x;i--)if(x>>i&1){if(p[i])x^=p[i];else{p[i]=x;break}} return p.filter(Boolean)};
function coord(v,B,d){const p=Array(d).fill(0),q=p.slice();for(let j=0;j<B.length;j++){let x=B[j],y=1<<j;for(let i=d-1;i>=0&&x;i--)if(x>>i&1){if(p[i]){x^=p[i];y^=q[i]}else{p[i]=x;q[i]=y;break}}}let z=0;for(let i=d-1;i>=0;i--) if(v>>i&1){if(!p[i])return null;v^=p[i];z^=q[i]}return z}
const span=(sel,n)=>basis(sel.flatMap(g=>g.options.flatMap(o=>o.cols)),n);
function intersection(A,B,n){const joined=A.concat(B),p=new Array(n).fill(0),q=p.slice(),w=[];for(let i=0;i<joined.length;i++){let x=joined[i],z=1<<i;while(x){const j=31-Math.clz32(x);if(!p[j]){p[j]=x;q[j]=z;break}x^=p[j];z^=q[j]}if(!x){let u=0;for(let j=0;j<A.length;j++)if(z>>j&1)u^=A[j];if(u)w.push(u)}}return basis(w,n)}

function tree(ids){if(ids.length===1)return {ids};const k=1+rand(ids.length-1);return {ids,l:tree(ids.slice(0,k)),r:tree(ids.slice(k))}}
const count=(G,n,t)=>{
 const sel=t.ids.map(i=>G[i]),out=G.filter((_,i)=>!t.ids.includes(i)),U=span(sel,n),V=span(out,n),B=intersection(U,V,n),p=U.length-B.length;
 let M=new Map(),add=(o)=>{const k=o.cols.length,dim=k-p;if(dim<0||dim>B.length||basis(o.cols,n).length!==k)return;const L=intersection(o.cols,B,n);if(L.length!==dim)return;const points=L.reduce((l,z)=>l.concat(l.map(w=>w^z)),[0]).sort((a,b)=>a-b);const key=k+":"+o.used+":"+points;const v=M.get(key);if(v)v.num+=o.num;else M.set(key,o)};
 if(!t.l)for(const o of sel[0].options)add({...o,num:1n});
 else for(const l of count(G,n,t.l))for(const r of count(G,n,t.r))add({cols:l.cols.concat(r.cols),used:l.used||r.used,num:l.num*r.num});
 return [...M.values()];
};
let checks=0;
for(let u=0;u<750;u++){
 const n=3+rand(6),m=3+rand(5),G=[];
 for(let j=0;j<m;j++)G.push({options:Array.from({length:2+rand(4)},(_,i)=>({cols:Array.from({length:rand(5)},()=>rand(1<<n)),used:i>0}))});
 if(span(G,n).length!==n){u--;continue}
 let c=[0n,0n];const brute=(i,a,b)=>{if(i===m){checks++;if(a.length===n&&basis(a,n).length===n)c[Number(b)]++;return}for(const o of G[i].options)brute(i+1,a.concat(o.cols),b||o.used)};
 brute(0,[],false);
 const v=[0n,0n];for(const o of count(G,n,tree(G.map((_,i)=>i))))v[Number(o.used)]+=o.num;
 if(c[0]!==v[0]||c[1]!==v[1])throw Error("count fixture "+u);
}
console.log({fixtures:750,literal:checks,flagTotals:1500});
