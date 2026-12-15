'use strict';
// Exact rooted insertion tree with seven runs. Required blue edges are completed by a seeded search.
const ok=(x,s)=>{if(!x)throw Error(s);}, R=n=>Array.from({length:n},(_,i)=>i);
const key=(a,b)=>a<b?a+':'+b:b+':'+a,ring=V=>V.map((x,i)=>[x,V[(i+1)%V.length]]);
const n=18,k=7,slots=R(k).map(i=>2*i), runs=R(k).map(i=>R(4).map(j=>n+4*i+j)),N=n+4*k;
const H=R(n).flatMap(x=>slots.includes(x)?[x,...runs[slots.indexOf(x)]]:[x]),red=ring(H),redset=new Set(red.map(([a,b])=>key(a,b)));
const B=[0,1,2].map(j=>R(n).filter(i=>i%3===j)), ra=R(N).map(()=>[]);
for(let i=1;i<k;++i){const p=(i-1)>>1,l=2*((i-1)&1);for(const [a,b] of [[runs[p][l],runs[i][0]],[runs[p][l+1],runs[i][3]]]){ra[a].push(b);ra[b].push(a);}}
const blocks=[],vis=new Set();
for(let x=n;x<N;++x)if(!vis.has(x)&&ra[x].length<2){let t=x,b=[];while(t!==undefined){b.push(t);vis.add(t);t=ra[t].find(z=>!vis.has(z));}blocks.push(b);}
ok(vis.size===N-n&&ra.every(l=>l.length<=2),'forest required port edges');
let seed=229627;function rand(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m;}
let T,dict;
for(let attempt=0;attempt<5000&&!T;attempt++){
 const blocks0=blocks.slice();for(let i=blocks0.length-1;i>0;--i){const j=rand(i+1);[blocks0[i],blocks0[j]]=[blocks0[j],blocks0[i]];}
 const word=blocks0.flatMap(b=>rand(2)?b:b.slice().reverse());
 if(ring(word).some(([a,b])=>redset.has(key(a,b))))continue;
 const all=red.concat(...B.map(ring),ring(word)),A=R(N).map(()=>[]);
 for(const [a,b] of all){A[a].push(b);A[b].push(a);}
 if(A.some(l=>l.length!==4||new Set(l).size!==4))continue;
 let good=true;
 for(let a=0;a<N&&good;++a)for(let b=a+1;b<N&&good;++b)for(let c=b+1;c<N&&good;++c){
  const s=R(N).find(z=>z!==a&&z!==b&&z!==c),v=new Set([s]),Q=[s];
  while(Q.length)for(const w of A[Q.pop()])if(w!==a&&w!==b&&w!==c&&!v.has(w)){v.add(w);Q.push(w);}
  if(v.size!==N-3)good=false;
 }
 if(good){T=word;dict=new Set(all.map(([a,b])=>key(a,b)));}
}
ok(T,'complete 4-connected fixture');
const reduced=ring(R(n)).concat(...B.map(ring)),A=R(n).map(()=>[]);
reduced.forEach(([a,b],id)=>{A[a].push([b,id]);A[b].push([a,id]);});
let checked=0,fullOmission=0,multi=0,witness;
function lift(V,S){
 const present=slots.map(j=>S.includes(j));if(!present[0])return; ++checked;
 function path(i){const P=[];for(let j=0;j<4;++j){P.push(runs[i][j]);if(j%2===0){let a=2*i+1+(j>>1);if(a<k&&!present[a])P.push(...path(a));}}return P;}
 const W=[];
 for(let j=0;j<n;++j){const a=V[j],id=S[j];W.push(a);if(slots.includes(id)){const p=path(slots.indexOf(id));W.push(...(a===id?p:p.slice().reverse()));}}
 ok(W.length===N&&new Set(W).size===N&&ring(W).every(([a,b])=>dict.has(key(a,b))),'tree lift');
 if(present.slice(1).every(x=>!x)){++fullOmission;witness??={V,W};}
 if(!present[1]&&!present[2])++multi;
}
function go(x,I,V,S){if(V.length===n){for(const [y,e] of A[x])if(y===0&&e>S[0])lift(V,S.concat(e));return;}
 for(const [y,e] of A[x])if(!(I>>y&1))go(y,I|(1<<y),V.concat(y),S.concat(e));}
go(0,1,[0],[]);ok(checked>0&&fullOmission>0&&multi>0,'real omitted tree');
console.log(JSON.stringify({N,k,T,checked,fullOmission,multi,deletedTriples:N*(N-1)*(N-2)/6,witness}));