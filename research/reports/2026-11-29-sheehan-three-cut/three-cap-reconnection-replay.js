/* Independent literal enumeration of all 15 matching reconnections. */
const n=12;
const cycle=x=>x.map((v,i)=>[v,x[(i+1)%x.length]]);
const red=cycle(Array.from({length:n},(_,i)=>i));
const blue=[[6,8,4],[0,10,2],[3,9,5,1,7,11]].flatMap(cycle);
const canon=([x,y])=>x<y?x+":"+y:y+":"+x;
const cuts=[[8,4],[10,2],[3,9]],C=new Set(cuts.map(canon));
const baseBlue=blue.filter(e=>!C.has(canon(e))),K=[...red,...baseBlue];
function* match(xs){if(xs.length===0){yield [];return;}
 const [a,...p]=xs;for(let i=0;i<p.length;i++)for(const q of match(p.filter((_,j)=>j!==i)))yield [[a,p[i]],...q];}
function connected(E){const S=new Set([0]);for(let i=0;i<n;i++)for(const[a,b]of E){
 if(S.has(a))S.add(b);if(S.has(b))S.add(a);
}return S.size===n;}
function rings(E,v0=0){
 const adj=Array.from({length:n},()=>[]);
 E.forEach(([v,w],i)=>{adj[v].push([w,i]);adj[w].push([v,i])});
 const seen=new Set();
 function dfs(x,vis,M){if(vis===(1<<n)-1){for(const [v,i]of adj[x])if(v===v0)seen.add(M|(1<<i));return}
 for(const [v,i]of adj[x])if(!(vis>>v&1))dfs(v,vis|(1<<v),M|(1<<i));
 }dfs(v0,1<<v0,0);return seen;
}
let found=0,total=0,parityMask=0,fullPairChecks=0;const connectivity=[],tuple=[];
for(const A of match(cuts.flat().sort((a,b)=>a-b))){
 const E=[...K,...A],all=(1<<E.length)-1,R=rings(E),v=[0,0,0,0],first=Array(E.length).fill(0);
 for(const M of R)if((M&1)&&R.has(all^M)){
  let k=M>>K.length;if(k===7)k=0;else if(k===3||k===5||k===6)k^=7;
  if(k!==0&&k!==1&&k!==2&&k!==4)throw Error("class");
  v[k?1+Math.log2(k):0]++;total++;for(let e=0;e<E.length;e++)first[e]+=M>>e&1;
 }
 const joined=connected([...baseBlue,...A]);connectivity.push(+joined);tuple.push(v);
 if(v.some(x=>(x&1)!==+joined))throw Error("scalar parity");
 if(v.reduce((s,x)=>s+x,0)%2||first.some(x=>x%2!==first[0]%2))throw Error("Thomason pair identity");
 if(joined)parityMask|=1<<found;found++;fullPairChecks+=E.length*(E.length-1)/2;
}
if(found!==15||rings([...red,...blue]).size!==135)throw Error("literal control");
console.log(JSON.stringify({reconnections:found,decompositions:total,parityMask,fullPairChecks,originalHamiltonCycles:135,connectivity,tuple}));
const commonBlue=[[2,0,3,1,7,9],[4,6,10],[5,8,11]].flatMap(cycle);
const protectedRoute=[0,2,1,3,4,5,6,7,8,9,10,11];
const inputSet=new Set([...red,...commonBlue].map(canon)),outSet=new Set(cycle(protectedRoute).map(canon));
if(inputSet.size!==24||!cycle(protectedRoute).every(e=>inputSet.has(canon(e)))||
  !red.slice(3).every(e=>outSet.has(canon(e)))||
  protectedRoute.every((v,i)=>v===i))throw Error("common-interval protected alternate");
console.log("common red/blue interval fixture verified");
