"use strict";
function census(){
let hit={},stats=[];
for(let n=6;n<=10;n++){
const all=(1<<n)-1, R=Array.from({length:n},(_,i)=>i), edge=(a,b)=>a<b?a*n+b:b*n+a, es=P=>P.map((v,i)=>edge(v,P[(i+1)%n])), re=es(R), rs=new Set(re);
const cuts=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++) cuts.push((1<<a)|(1<<b)|(1<<c));
let cnt=0;function blue(P,vm){
let u=P.at(-1);if(vm!==all){for(let w=1;w<n;w++)if(!(vm>>w&1)&&!rs.has(edge(u,w)))blue([...P,w],vm|1<<w);return}
if(P[1]>u||rs.has(edge(u,0)))return;
let be=es(P),beSet=new Set(be), ee=[...re,...be], adj=Array.from({length:n},()=>[]);for(const e of ee){let a=e/n|0,b=e%n;adj[a].push(b);adj[b].push(a)}
let hs;
for(const S of cuts){
let t=ee.filter(e=>(S>>(e/n|0)&1)&&(S>>(e%n)&1)).length;if(t>1||hit[t])continue;
let comps=[],seen=S;
for(let i=0;i<n;i++)if(!(seen>>i&1)){let q=[i],M=0;seen|=1<<i;for(let j=0;j<q.length;j++){let x=q[j];M|=1<<x;for(const y of adj[x])if(!(seen>>y&1)){seen|=1<<y;q.push(y)}}comps.push(M)}
if(comps.length!==2)continue;
let side=e=>comps.findIndex(M=>(M>>(e/n|0)&1)||(M>>(e%n)&1));
if(!hs){hs=[];function hc(Q,m){let u=Q.at(-1);if(m===all){if(Q[1]<u&&adj[u].includes(0))hs.push(es(Q));return}for(const w of adj[u])if(!(m>>w&1))hc([...Q,w],m|1<<w)}hc([0],1)}
for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)for(let k=j+2;k<n;k++){
if(i===0&&k===n-1)continue;
let marks=[re[i],re[j],re[k]],ss=marks.map(side);if(!ss.includes(0)||!ss.includes(1))continue;
let alts=hs.filter(h=>marks.every(e=>h.includes(e))&&h.some(e=>!rs.has(e)));if(!alts.length)continue;
const pat=h=>cutsig(h); function cutsig(h){return [h.filter(e=>side(e)<0).sort((x,y)=>x-y).join(','),...R.filter(x=>S>>x&1).map(x=>h.filter(e=>(e/n|0)===x||e%n===x).map(side).sort().join(','))].join('|')} if(alts.some(h=>pat(h)===pat(re)))continue;
hit[t]={n,R,P,S:R.filter(x=>S>>x&1),components:comps.map(M=>R.filter(x=>M>>x&1)),marks,alts,total:hs.length};
}
}
cnt++;
}blue([0],1);stats.push(cnt);if(hit[0]&&hit[1])break;
}return {hit,stats}}

const result=census();
const expected={0:{n:7,total:24,alts:3},1:{n:9,total:40,alts:3}};
for(const t of [0,1]) {const h=result.hit[t], e=expected[t]; if(h.n!==e.n||h.total!==e.total||h.alts.length!==e.alts)throw Error("witness changed");}
if(JSON.stringify(result.stats)!=="[3,23,177,1553]")throw Error("enumeration count");
console.log(JSON.stringify(result,null,2));

function censusMarkedInternal(){
let hit={},stats=[];
for(let n=6;n<=9;n++){
const all=(1<<n)-1, R=Array.from({length:n},(_,i)=>i), edge=(a,b)=>a<b?a*n+b:b*n+a, es=P=>P.map((v,i)=>edge(v,P[(i+1)%n])), re=es(R), rs=new Set(re);
const cuts=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++) cuts.push((1<<a)|(1<<b)|(1<<c));
let cnt=0;function blue(P,vm){
let u=P.at(-1);if(vm!==all){for(let w=1;w<n;w++)if(!(vm>>w&1)&&!rs.has(edge(u,w)))blue([...P,w],vm|1<<w);return}
if(P[1]>u||rs.has(edge(u,0)))return;
let be=es(P),beSet=new Set(be), ee=[...re,...be], adj=Array.from({length:n},()=>[]);for(const e of ee){let a=e/n|0,b=e%n;adj[a].push(b);adj[b].push(a)}
let hs;
for(const S of cuts){
let t=ee.filter(e=>(S>>(e/n|0)&1)&&(S>>(e%n)&1)).length;if(t!==1||hit[t])continue;
let comps=[],seen=S;
for(let i=0;i<n;i++)if(!(seen>>i&1)){let q=[i],M=0;seen|=1<<i;for(let j=0;j<q.length;j++){let x=q[j];M|=1<<x;for(const y of adj[x])if(!(seen>>y&1)){seen|=1<<y;q.push(y)}}comps.push(M)}
if(comps.length!==2)continue;
let side=e=>comps.findIndex(M=>(M>>(e/n|0)&1)||(M>>(e%n)&1));
if(!hs){hs=[];function hc(Q,m){let u=Q.at(-1);if(m===all){if(Q[1]<u&&adj[u].includes(0))hs.push(es(Q));return}for(const w of adj[u])if(!(m>>w&1))hc([...Q,w],m|1<<w)}hc([0],1)}
for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)for(let k=j+2;k<n;k++){
if(i===0&&k===n-1)continue;
let marks=[re[i],re[j],re[k]],ss=marks.map(side);if(!ss.includes(0)||!ss.includes(1)||!ss.includes(-1))continue;
let alts=hs.filter(h=>marks.every(e=>h.includes(e))&&h.some(e=>!rs.has(e)));if(!alts.length)continue;
const pat=h=>cutsig(h); function cutsig(h){return [h.filter(e=>side(e)<0).sort((x,y)=>x-y).join(','),...R.filter(x=>S>>x&1).map(x=>h.filter(e=>(e/n|0)===x||e%n===x).map(side).sort().join(','))].join('|')} if(alts.some(h=>pat(h)===pat(re)))continue;
hit[t]={n,R,P,S:R.filter(x=>S>>x&1),components:comps.map(M=>R.filter(x=>M>>x&1)),marks,alts,total:hs.length};
}
}
cnt++;
}blue([0],1);stats.push(cnt);if(hit[0]&&hit[1])break;
}return {hit,stats}}

const m=censusMarkedInternal().hit[1];
if(m.n!==9||m.total!==40||m.alts.length!==3)throw Error("marked internal witness");
console.log(JSON.stringify(m,null,2));
