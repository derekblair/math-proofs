
function path(F,x,y){let z=y;while(F.p[z]!==-1&&F.p[z]!==x)z=F.p[z];return F.p[z]===x?F.s[z]:null}
function project(F,K){let p={},s={};for(let x of K){let a=F.p[x];while(a!==-1&&!K.has(a))a=F.p[a];p[x]=a;s[x]=a===-1?0:path(F,a,x)}return{p,s}}
function compress(F,M){let C=new Set(M);for(let x of M)for(let a=F.p[x];a!==-1;a=F.p[a])C.add(a);let ch={};for(let x of C){let a=F.p[x];if(a!==-1)ch[a]=(ch[a]||0)+1}let K=new Set([...C].filter(x=>M.has(x)||(ch[x]||0)>=2));return project(F,K)}
function ids(F){return Object.keys(F.p).map(Number).sort((a,b)=>a-b)}
function fingerprint(F){return ids(F).map(x=>[x,F.p[x],F.s[x]].join(':')).join(',')}
const cache=new Map();
function forests(V){let k=V.join(','),cached=cache.get(k);if(cached)return cached;let out=[],p={};function rec(i){if(i<V.length){let x=V[i];for(let y of [-1,...V])if(y!==x){p[x]=y;rec(i+1)}return}for(let x of V){let seen=new Set();for(let z=x;z!==-1;z=p[z]){if(seen.has(z))return;seen.add(z)}}let nonroots=V.filter(x=>p[x]!==-1);for(let bits=0;bits<1<<nonroots.length;bits++){let s={};for(let x of V)s[x]=0;for(let j=0;j<nonroots.length;j++)s[nonroots[j]]=bits>>j&1;out.push({p:{...p},s})}}rec(0);cache.set(k,out);return out}
function dedup(A){let m=new Map();for(let F of A)m.set(fingerprint(F),F);return [...m.values()]}
function edgeAllowed(F,a,b,lookup){let x=lookup[a],y=lookup[b];if(!x||!y||x.pair===y.pair)return true;let s=path(F,x.pair,y.pair);if(s!==null)return s===x.side;s=path(F,y.pair,x.pair);return s!==null&&s===y.side}
function stepIntro(states,bag,pair,marks){if(pair==null||marks.has(pair))return states;marks=new Set([...marks,pair]);let ans=[];for(let S of states){let K=new Set(ids(S)),target=fingerprint(S);for(let H of forests([...K,pair].sort((a,b)=>a-b)))if(fingerprint(project(H,K))===target)ans.push(compress(H,marks))}return dedup(ans)}
function filterEdge(states,a,b,lookup){return states.filter(F=>edgeAllowed(F,a,b,lookup))}
function stepForget(states,marks){return dedup(states.map(F=>compress(F,marks)))}
function join(A,B,marks){let ans=[];for(let S of A)for(let T of B){let K=new Set(ids(S)),L=new Set(ids(T));if([...K].some(x=>L.has(x)&&!marks.has(x)))throw Error('private pair overlap');let U=[...new Set([...K,...L])].sort((a,b)=>a-b),s=fingerprint(S),t=fingerprint(T);for(let H of forests(U))if(fingerprint(project(H,K))===s&&fingerprint(project(H,L))===t)ans.push(compress(H,marks))}return dedup(ans)}
function signature(M){let lookup={};M.forEach(([a,b],i)=>{lookup[a]={pair:i,side:0};lookup[b]={pair:i,side:1}});return lookup}
function marks(bag,L){return new Set([...bag].filter(v=>L[v]).map(v=>L[v].pair))}
function branch(order,keep,E,L,early){let F=[{p:{},s:{}}],bag=new Set();for(let v of order){let old=marks(bag,L);F=stepIntro(F,bag,L[v]?.pair,old);bag.add(v);for(let [a,b] of E)if((a===v&&bag.has(b))||(b===v&&bag.has(a)))F=filterEdge(F,a,b,L);if(early){for(let u of [...bag])if(!keep.has(u)&&!E.some(([a,b])=>(a===u&&!order.slice(0,order.indexOf(v)+1).includes(b))||(b===u&&!order.slice(0,order.indexOf(v)+1).includes(a)))){bag.delete(u);F=stepForget(F,marks(bag,L))}}}
for(let u of [...bag])if(!keep.has(u)){bag.delete(u);F=stepForget(F,marks(bag,L))}return F}
function feasiblePath(n,E,M){let L=signature(M);return branch([...Array(n).keys()],new Set(),E,L,true).length>0}
function feasibleJoin(E,M){let L=signature(M),K=new Set([0,1]),A=branch([0,1,2,3],K,E.filter(([a,b])=>a<4&&b<4),L,true),B=branch([0,1,4,5],K,E.filter(([a,b])=>[0,1,4,5].includes(a)&&[0,1,4,5].includes(b)&&!(a===0&&b===1)),L,true);return join(A,B,marks(K,L)).length>0}
function matchings(n,E){let adj=Array.from({length:n},()=>new Set());for(let[a,b]of E){adj[a].add(b);adj[b].add(a)}let out=[];function rec(V,M){if(!V.length){out.push(M);return}let[a,...R]=V;rec(R,M);for(let b of R)if(adj[a].has(b))rec(R.filter(x=>x!==b),[...M,[a,b]])}rec([...Array(n).keys()],[]);return out}
function isUR(E,M){let S=new Set(M.flat()),adj={};for(let v of S)adj[v]=[];for(let[a,b]of E)if(S.has(a)&&S.has(b)){adj[a].push(b);adj[b].push(a)}function count(V){if(!V.length)return 1;let[a,...R]=V,c=0;for(let b of R)if(adj[a].includes(b)){c+=count(R.filter(x=>x!==b));if(c>=2)return 2}return c}return count([...S])===1}

function insertNode(F,x){let out=[];for(let a of [-1,...ids(F)]){let child=ids(F).filter(y=>F.p[y]===a);for(let mask=0;mask<1<<child.length;mask++){let moved=child.filter((y,i)=>mask>>i&1);if(a!==-1&&moved.some(y=>F.s[y]!==F.s[moved[0]]))continue;for(let incoming of a===-1?[0]:moved.length?[F.s[moved[0]]]:[0,1])for(let bits=0;bits<1<<moved.length;bits++){let p={...F.p,[x]:a},s={...F.s,[x]:incoming};moved.forEach((y,i)=>{p[y]=x;s[y]=bits>>i&1});out.push({p,s})}}}return out}
function ren(F,m){let p={},s={};for(let x of ids(F)){p[m[x]]=F.p[x]===-1?-1:m[F.p[x]];s[m[x]]=F.s[x]}return{p,s}}
function canonical(F,P,value){P=P.map(x=>({...x,live:[...x.live].sort((a,b)=>a[0]-b[0])})).sort((a,b)=>a.live[0][0]-b.live[0][0]);let M=new Set(P.map(x=>x.id));F=compress(F,M);let map={};P.forEach((x,i)=>map[x.id]=i);let A=ids(F).filter(x=>!M.has(x));let best=null,bestF;function perm(i,left){if(i===A.length){let H=ren(F,map),k=fingerprint(H);if(best===null||k<best){best=k;bestF=H}return}for(let z of left){map[A[i]]=z;perm(i+1,left.filter(x=>x!==z))}}perm(0,A.map((_,i)=>i+P.length));P=P.map((x,i)=>({...x,id:i}));let pk=P.map(x=>[x.live.map(y=>y.join('.')).join('/'),+x.private,+x.confirmed].join(':')).join(';');return {F:bestF,P,value,key:pk+'|'+best}}
function keep(list){let m=new Map();for(let s of list)if(!m.has(s.key)||m.get(s.key).value<s.value)m.set(s.key,s);return [...m.values()]}
function pairOf(S,v){for(let x of S.P)for(let [y,s] of x.live)if(y===v)return{x,s};return null}
function introduce(S,v){let ans=[S];for(let p of S.P)if(p.live.length===1&&!p.private&&!p.confirmed){let P=S.P.map(x=>x.id===p.id?{...x,live:[...x.live,[v,1-x.live[0][1]]]}:x);ans.push(canonical(S.F,P,S.value))}
let x=Math.max(-1,...ids(S.F))+1;for(let F of insertNode(S.F,x))for(let side of [0,1])ans.push(canonical(F,[...S.P,{id:x,live:[[v,side]],private:false,confirmed:false}],S.value));return ans}
function edge(S,u,v){let a=pairOf(S,u),b=pairOf(S,v);if(!a||!b)return S;if(a.x.id===b.x.id){if(a.x.confirmed)return null;return canonical(S.F,S.P.map(x=>x.id===a.x.id?{...x,confirmed:true}:x),S.value+1)}let f=path(S.F,a.x.id,b.x.id);if(f!==null)return f===a.s?S:null;f=path(S.F,b.x.id,a.x.id);return f!==null&&f===b.s?S:null}
function forget(S,v){let a=pairOf(S,v);if(!a)return S;if(!a.x.confirmed)return null;let P=S.P.filter(x=>x.id!==a.x.id);if(a.x.live.length===2)P.push({...a.x,live:a.x.live.filter(y=>y[0]!==v),private:true});return canonical(S.F,P,S.value)}
function combine(A,B){if(A.P.length!==B.P.length)return [];let P=[];for(let i=0;i<A.P.length;i++){let a=A.P[i],b=B.P[i];if(JSON.stringify(a.live)!==JSON.stringify(b.live)||(a.private&&b.private)||(a.confirmed&&b.confirmed))return [];P.push({...a,private:a.private||b.private,confirmed:a.confirmed||b.confirmed})}
let m={};for(let x of ids(B.F))m[x]=x<P.length?x:x+ids(A.F).length-P.length;let T=ren(B.F,m),K=new Set(ids(T)),target=fingerprint(T),C=[A.F];for(let x of ids(T).filter(x=>x>=P.length)){let D=[];for(let H of C)D.push(...insertNode(H,x));C=D}let ans=[];for(let H of C)if(fingerprint(project(H,K))===target)ans.push(canonical(H,P,A.value+B.value));return ans}
function optBranch(order,keepBag,E,early){let states=[canonical({p:{},s:{}},[],0)],bag=new Set(),seen=new Set();for(let v of order){states=keep(states.flatMap(S=>introduce(S,v)));bag.add(v);seen.add(v);for(let [a,b] of E)if(a===v&&bag.has(b)||b===v&&bag.has(a))states=keep(states.map(S=>edge(S,a,b)).filter(Boolean));if(early)for(let u of [...bag])if(!keepBag.has(u)&&!E.some(([a,b])=>a===u&&!seen.has(b)||b===u&&!seen.has(a))){states=keep(states.map(S=>forget(S,u)).filter(Boolean));bag.delete(u)}}
for(let u of [...bag])if(!keepBag.has(u)){states=keep(states.map(S=>forget(S,u)).filter(Boolean));bag.delete(u)}return states}
function optPath(n,E){return Math.max(...optBranch([...Array(n).keys()],new Set(),E,true).map(S=>S.value))}
function optJoin(E){let K=new Set([0,1]),A=optBranch([0,1,2,3],K,E.filter(([a,b])=>a<4&&b<4),true),B=optBranch([0,1,4,5],K,E.filter(([a,b])=>[0,1,4,5].includes(a)&&[0,1,4,5].includes(b)&&!(a===0&&b===1)),true);let C=[];for(let a of A)for(let b of B)C.push(...combine(a,b));C=keep(C);for(let v of K)C=keep(C.map(S=>forget(S,v)).filter(Boolean));return Math.max(...C.map(S=>S.value))}
function brute(n,E){return Math.max(...matchings(n,E).filter(M=>isUR(E,M)).map(M=>M.length))}

for(let n=1;n<=4;n++){let g=0;let P=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)P.push([a,b]);for(let m=0;m<1<<P.length;m++){let E=P.filter((_,i)=>m>>i&1),a=optPath(n,E),b=brute(n,E);if(a!==b)throw Error(JSON.stringify({failure:n,E,a,b}));g++}console.log({n,g,result:'PASS'})}
let seed=650672;const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0,(seed>>>8)%n);
let graphs=0;for(let i=0;i<200;i++){let n=5,E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd(3)===0)E.push([a,b]);let x=optPath(n,E),y=brute(n,E);if(x!==y)throw Error(JSON.stringify({failure:E,x,y}));graphs++}console.log({path_random_n5:graphs,result:'PASS'});
graphs=0;for(let i=0;i<200;i++){let E=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)if(!(a>=2&&a<=3&&b>=4)&&rnd(3)===0)E.push([a,b]);let x=optJoin(E),y=brute(6,E);if(x!==y)throw Error(JSON.stringify({failure:E,x,y}));graphs++}console.log({join_random_n6:graphs,result:'PASS'})

/* Virtual-root regression tests, Peter _358/_362. */
const roots={p:{0:-1,1:-1},s:{0:0,1:0}};
const virtual=insertNode(roots,2).filter(F=>F.p[2]===-1&&F.p[0]===2&&F.p[1]===2);
const bitPairs=new Set(virtual.map(F=>[F.s[0],F.s[1]].join(',')));
if(bitPairs.size!==4||!bitPairs.has('0,1')||!bitPairs.has('1,0'))throw Error('virtual root grouping wrongly constrained');
const real={p:{0:-1,1:0,2:0},s:{0:0,1:0,2:1}};
const impossible=insertNode(real,3).filter(F=>F.p[3]===0&&F.p[1]===3&&F.p[2]===3);
if(impossible.length)throw Error('real parent opposite first-side grouping allowed');
const virtualRootFixture=[[0,1],[2,3],[4,5],[0,4],[2,5]];
const M=[[0,1],[2,3],[4,5]];
if(!isUR(virtualRootFixture,M)||!feasiblePath(6,virtualRootFixture,M)||optPath(6,virtualRootFixture)!==3||brute(6,virtualRootFixture)!==3)throw Error('six-vertex path failed');
let prior=optBranch([0,1,2,3],new Set([0,2]),[[0,1],[2,3]],true).filter(S=>S.value===2&&S.P.length===2&&S.P.every(x=>x.private&&x.confirmed)&&ids(S.F).length===2&&ids(S.F).every(x=>S.F.p[x]===-1));
if(prior.length===0)throw Error('two-root predecessor absent');
let expanded=prior.flatMap(S=>introduce(S,4)).filter(S=>{
 let a=pairOf(S,0),b=pairOf(S,2),v=pairOf(S,4);return a&&b&&v&&a.x.id!==b.x.id&&v.x.id!==a.x.id&&v.x.id!==b.x.id&&S.F.p[v.x.id]===-1&&S.F.p[a.x.id]===v.x.id&&S.F.p[b.x.id]===v.x.id&&S.F.s[a.x.id]===v.s&&S.F.s[b.x.id]===1-v.s
});
if(expanded.length===0)throw Error('actual opposite-side new-root states missing');
let extended=expanded.map(S=>edge(S,4,0)).filter(Boolean).flatMap(S=>introduce(S,5)).filter(S=>pairOf(S,4)&&pairOf(S,5)&&pairOf(S,4).x.id===pairOf(S,5).x.id).map(S=>edge(S,4,5)).filter(Boolean).map(S=>edge(S,5,2)).filter(Boolean);
for(let v of [0,2,4,5])extended=keep(extended.map(S=>forget(S,v)).filter(Boolean));
if(!extended.some(S=>S.value===3&&S.P.length===0&&ids(S.F).length===0))throw Error('targeted root fixture cannot complete');
console.log({virtual_root:{bitPairs:[...bitPairs].sort(),realParentInvalidGroupings:impossible.length,priorStates:prior.length,oppositeSideIntroductions:expanded.length,terminalStates:extended.length,fixtureOptimum:3,result:'PASS'}});

