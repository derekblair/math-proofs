const nreal=17, rooted=[[],[[]]];
for(let n=2;n<=10;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function f(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat([w]));}
 }
 f(n-1,0,[]);rooted[n]=P;
}
function skels(n){
 const R=new Map();
 for(const t of rooted[n]){
  const A=[];function walk(t,p){const v=A.length;A.push([]);if(p>=0){A[p].push(v);A[v].push(p);}for(const s of t)walk(s,v);}
  walk(t,-1);
  function key(u,p){return "("+A[u].filter(w=>w!==p).map(w=>key(w,u)).sort().join("")+")";}
  const code=A.map((_,u)=>key(u,-1)).sort()[0];
  R.set(code,A);
 }
 return [...R.values()];
}


const counts=[0,1,1,1,2,3,6,11,23,47,106];
function down(A,r){
 let m=0,c=0,h=0;
 const E=A.map(()=>[]),P=A.map(()=>0);
 function go(v,p){for(const [w,s] of A[v])if(w!==p){if(s<0){m++;E[v].push(w);E[w].push(v);P[v]++;}go(w,v);}}
 go(r,-1);const seen=new Set();
 function flood(u){if(seen.has(u))return;seen.add(u);for(const v of E[u])flood(v);}
 for(const [u,e] of E.entries())if(e.length){h+=Number(P[u]===0);if(!seen.has(u)){c++;flood(u);}}
 return m-c+h;
}
let totals=0;
for(let n=2;n<=10;n++){
 const B=skels(n); if(B.length!==counts[n])throw Error('shape census');
 let ct=0;
 for(const U of B){
  const E=U.flatMap((a,x)=>a.filter(y=>x<y).map(y=>[x,y]));const l=U.filter(a=>a.length===1).length,S=n+l-2;
  for(let y=0;y<1<<E.length;y++){
   const A=U.map(()=>[]),R=U.map(()=>[]);
   for(const [i,[u,v]] of E.entries()){
    const s=(y>>i&1)?1:-1;
    A[u].push([v,s]);A[v].push([u,-s]);R[u].push([v,-s]);R[v].push([u,s]);
   }
   const indeg=A.map(L=>L.filter(([v,s])=>s<0).length),outdeg=A.map((L,v)=>L.length-indeg[v]);
   const f=A.map((_,v)=>down(A,v)),g=R.map((_,v)=>down(R,v));
   const delta=Math.min(...f,...g),J=[];
   for(let r=0;r<n;r++){
    let z=Number(A[r].length===1)+Number(indeg[r]&&outdeg[r]?1:0);
    function go(v,p){const child=A[v].filter(([w])=>w!==p);if(v!==r&&child.some(([,s])=>s>0)&&child.some(([,s])=>s<0))z++;for(const [u] of child)go(u,v);}
    go(r,-1);J.push(z);
    if(f[r]+g[r]!==S-z)throw Error('exact same-root sum');
    if((indeg[r]&&f[r]===delta)||(outdeg[r]&&g[r]===delta))throw Error('not source/sink');
   }
   for(const [u,a] of A.entries())for(const [v,s] of a)if(s===1&&(f[v]-f[u]!==1+Number(indeg[v]>=2)||g[u]-g[v]!==1+Number(outdeg[u]>=2)))throw Error('exact arc step');
   let W=0,L=0;
   function path(q,v,pf,pg,len){
    W=Math.max(W,pf+J[v],pg+J[q]);L=Math.max(L,len);
    for(const [w,s] of A[v])if(s===1)path(q,w,pf+1+Number(indeg[w]>=2),pg+1+Number(outdeg[v]>=2),len+1);
   }
   for(let q=0;q<n;q++)path(q,q,0,0,0);
   if(2*delta+W>S)throw Error('weighted path capacity');
   if(Math.min(...f)+Math.min(...g)+W>S)throw Error("weighted separate-minima capacity");
   if(n===5 && l===3 && delta>1)throw Error("small order five capacity");
   if(W<L+indeg.filter((d,v)=>d>=2&&outdeg[v]>=2).length)throw Error('lower structural bound');
   if(L===1){
    const a=f.find((x,v)=>!indeg[v]),b=g.find((x,v)=>!outdeg[v]);
    if(a+b!==n+l-4)throw Error('antidirected sum');
   }
   if(delta>Math.floor(S/2)-1)throw Error('one-seat theorem');
   ct++;
  }
 }
 totals+=ct;console.log(n,B.length,ct);
}
console.log('EXACT-GAMMA-WALK-CHECK-PASS',totals);
