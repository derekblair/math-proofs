const printResult = x => console.log(JSON.stringify(x));
function treeGraph(shape){
 const E=[], leaves=[];let n=0;
 const go=(T)=>{const u=n++;if(T.length)for(const c of T){const v=go(c);E.push([u,v]);}else leaves.push(u);return u;};
 go(shape);return {n,E,leaves};
}
function edges(G,mode){
 const t=G.E.slice();
 if(mode==="H"){const k=G.n++;t.push([k,0]);const l=[k,...G.leaves];for(let i=0;i<l.length;i++)t.push([l[i],l[(i+1)%l.length]]);}
 else {for(let i=1;i<G.leaves.length;i++)t.push([G.leaves[i-1],G.leaves[i]]);}
 return t;
}
function cycle(n,E,L){
 const A=Array.from({length:n},()=>[]);
 for(const [u,v] of E){A[u].push(v);A[v].push(u);}
 for(let s=0;s<n;s++){
  const f=(u,U,k)=>{
   if(k===L-1)return A[u].includes(s);
   for(const v of A[u])if(v>s&&!(U&(1n<<BigInt(v)))&&f(v,U|(1n<<BigInt(v)),k+1))return true;
   return false;
  };
  if(f(s,1n<<BigInt(s),0))return true;
 }
 return false;
}
const route=(n,E,a,b)=>{
 let C=new Set();const f=(u,U,z)=>{if(u===b){C.add(z);return;}for(const e of E)if(e.includes(u)){
   const v=e.find(x=>x!==u);if(!U.includes(v))f(v,[...U,v],z+1);
 }};f(a,[a],0);return [...C].sort((x,y)=>x-y);
};

const A=[],B=[[],[]],C=[B,B]; const forms=[];
for(const K of [[A,A,A],[A,B,B],[A,C,C]]){
 const G=treeGraph(K), E=G.E.slice(), P=E.filter(e=>e.includes(0)).map(e=>e[1]);for(let i=0;i<G.leaves.length;i++)E.push([G.leaves[i],G.leaves[(i+1)%G.leaves.length]]);forms.push({n:G.n,E:E.filter(e=>!e.includes(0)),P});
}
for(const K of [B,C]){
 const G=treeGraph(K), E=edges(G,"F");forms.push({n:G.n,E,P:[0,G.leaves[0],G.leaves.at(-1)]});
}
for(const {n,E,P} of forms) printResult({n,P,E,S:[[0,1],[0,2],[1,2]].map(([a,b])=>route(n,E,P[a],P[b]))});

const P3=[[0,1],[0,2],[1,2]], perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
let tested=0;
for(const left of forms)for(const right of forms)for(const p of perms){
 const S=left.n+1; const E=[...left.E,...right.E.map(e=>e.map(x=>x+S)),...left.P.map((x,i)=>[x,right.P[p[i]]+S])];
 let a=false;
 for(const [i,j] of P3){
  const l=route(left.n,left.E,left.P[i],left.P[j]),r=route(right.n,right.E,right.P[p[i]],right.P[p[j]]);
  a ||= l.some(x=>r.some(y=>[4,8,16].includes(x+y+2)));
 }
 if (!a || ![4,8,16].some(L=>cycle(S+right.n,E,L)))throw Error("bad join");
 tested++;
}
printResult({tested});
