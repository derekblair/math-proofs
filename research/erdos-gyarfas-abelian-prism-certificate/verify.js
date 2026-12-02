
const assert=(condition,message="assert")=>{if(!condition)throw Error(message);};
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
function* choose(n,r,i=0,S=[]){
 if(r===0){yield S;return;}
 for(let j=i;j<=n-r;j++)yield*choose(n,r-1,j+1,[...S,j]);
}
function det(A){
 if(!A.length)return 1n;
 let s=0n;
 for(let j=0;j<A.length;j++)if(A[0][j])s+=(j%2?-1n:1n)*BigInt(A[0][j])*det(A.slice(1).map(R=>R.filter((_,i)=>i!==j)));
 return s;
}
function sig(A,d){
 for(let r=Math.min(A.length,d);r>=1;r--){
  let g=0n;
  for(const I of choose(A.length,r))for(const J of choose(d,r)){
   g=gcd(g,det(I.map(i=>J.map(j=>A[i][j]))));if(g===1n)return [r,1n];
  }
  if(g)return[r,g];
 }
 return [0,1n];
}
const equal=(x,y)=>x[0]===y[0]&&x[1]===y[1];
function verifier(F){
 let {n,edges,cert}=F;
 const tree=[];
 for(const e of edges){
  let [u,v]=e;
  function component(u){
   const Y=new Set([u]), stack=[u];
   while(stack.length){const x=stack.pop();for(const j of tree){ if(j.includes(x)){const h=j[0]===x?j[1]:j[0];if(!Y.has(h)){Y.add(h);stack.push(h);}}}}
   return Y;
  }
  if(!component(u).has(v))tree.push(e);
 }
 assert(tree.length===n-1);let q=0,d=edges.length-tree.length;
 const gain=edges.map(()=>Array(d).fill(0));
 edges.forEach((e,k)=>{if(!tree.includes(e)){gain[k].fill(0);gain[k][q++]=1;}});
 function walk(W){
  const D=W.length;
  assert([4,8,16,32].includes(D));
  const P=[Array(d).fill(0)];
  for(let i=0;i<D;i++){
   const u=W[i],v=W[(i+1)%D];
   const j=edges.findIndex(e=>e.includes(u)&&e.includes(v));
   assert(u!==v&&j>=0);
   const sign=edges[j][0]===u?1:-1;
   P.push(P.at(-1).map((p,k)=>p+sign*gain[j][k]));
  }
  return P;
 }
 const sigs=cert.map(x=>sig(x.L,d));
 let seen=new Set, todo=[cert.findIndex(v=>!v.L.length)], allCollisions=0, st={};
 assert(todo[0]>=0);
 for(let k=0;k<todo.length;k++){
  let i=todo[k];if(seen.has(i))continue;seen.add(i);
  let {L,V}=cert[i],P=walk(V);
  assert(equal(sig([...L,P.at(-1)],d),sigs[i]),"nonclosed");
  st[V.length]=(st[V.length]??0)+1;
  for(let x=0;x<V.length;x++)for(let y=x+1;y<V.length;y++)if(V[x]===V[y]){
   let t=P[x].map((v,j)=>v-P[y][j]),B=[...L,t],f=sig(B,d);
   assert(!equal(f,sigs[i]),"nonsimple");
   const child=cert.findIndex((N,j)=>equal(sigs[j],f)&&equal(sig([...B,...N.L],d),f));
   assert(child>=0,"missing lattice");
   allCollisions++;todo.push(child);
  }
 }
 assert(seen.size===cert.length,"unreachable nodes");
 // Independent exhaustive short-cycle absence: enumerate base walks using
 // a different voltage tree (reversed edge order). Every simple cycle has
 // a fiber translate starting at 0, and DFS keeps literal (vertex,chain)
 // pairs distinct. Also verify the certified root walk fits modulus q0.
 const root=cert.find(x=>!x.L.length),P=walk(root.V);
 const min=root.V.length;
 let q0=33,box=0;
 for(let i=0;i<root.V.length;i++)for(let j=i+1;j<root.V.length;j++)if(root.V[i]===root.V[j]){
  let t=P[i].map((v,k)=>v-P[j][k]);
  box=Math.max(box,...t.map(Math.abs));
  assert(t.some(v=>v%q0!==0));
 }
 const chords2=[],tree2=[];
 for(const e of [...edges].reverse()){
  const C=new Set([e[0]]),todo=[e[0]];
  for(let i=0;i<todo.length;i++)for(const [u,v] of tree2){
   let w=todo[i]===u?v:todo[i]===v?u:-1;
   if(w>=0&&!C.has(w)){C.add(w);todo.push(w);}
  }
  (C.has(e[1])?chords2:tree2).push(e);
 }
 const rows=Array.from({length:n},()=>[]);
 for(const e of edges){
  let j=chords2.indexOf(e),[u,v]=e;
  rows[u].push([v,j,1]);rows[v].push([u,j,-1]);
 }
 let prefixes=0;
 for(let limit=4;limit<min;limit*=2){
  for(let s=0;s<n;s++){
   const X=Array(d).fill(0), S=new Set([s+":"+X.join(",")]);
   function dfs(u,k){
    prefixes++;
    for(const [v,j,b] of rows[u]){
     if(j>=0)X[j]+=b;
     if(k===limit){assert(!(v===s&&X.every(x=>x===0)),"unexpected short cycle");}
     else {
      const id=v+":"+X.join(",");
      if(!S.has(id)){S.add(id);dfs(v,k+1);S.delete(id);}
     }
     if(j>=0)X[j]-=b;
    }
   }
   dfs(s,1);
  }
 }
 return {base:F.name,n,rank:d,nodes:cert.length,st,allCollisions,leastRootCycle:min,absencePrefixes:prefixes,box,q0};
}

const fixtures=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(fixtures.map(verifier),null,2));
