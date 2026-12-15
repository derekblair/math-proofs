
function atomExample(s){
 const m=6*s+2,n=2*m;  // m even, generous slack
 const B0=[[1,3],[2,4],[5,6],[0,7]];
 let order=Array.from({length:s*4},(_,j)=>[j>>2,j%4]);
 for(let i=0;i<s;i++){
  const p=4*i+3,q=(4*(i+1))%order.length;[order[p],order[q]]=[order[q],order[p]];
 }
 // From the alternating atom starting at 0, blue keeps shore, red changes shore.
 let queue=[0], c=Array(8).fill(-1),mate=new Map(B0.flatMap(([u,v])=>[[u,v],[v,u]]));c[0]=0;
 for(let i=0;i<queue.length;i++){
  const u=queue[i];
  for(let [v,b] of [[u^1,c[u]^1],[mate.get(u),c[u]]]){
    if(c[v]===-1){c[v]=b;queue.push(v)}else if(c[v]!==b)throw Error("shore contradiction");
  }
 }
 let verts=Array.from({length:s},()=>Array(8));let x=0;
 for(let [i,j] of order){while(x%2!==c[2*j])x++;verts[i][2*j]=x;verts[i][2*j+1]=x+1;x+=2;}
 const A=verts.map(v=>B0.map(([i,j])=>[v[i],v[j]]));
 const F=A.flat(),O=F.filter(e=>e[0]%2===0),E=F.filter(e=>e[0]%2===1);
 const unused=p=>Array.from({length:m},(_,j)=>2*j+p).filter(x=>!F.flat().includes(x));
 const O0=unused(0),E0=unused(1);
 return {n,order,c,verts,A,cuts:verts.map(v=>v.filter((_,j)=>j%2===0)),blue:[O[0].concat(O0[0]),O.slice(1).flat().concat(O0.slice(1)),E.flat().concat(E0)]};
}

function check(z){
 const {n,A,cuts,blue}=z;
 const key=(u,v)=>Math.min(u,v)*n+Math.max(u,v);
 const red=Array.from({length:n},(_,i)=>key(i,(i+1)%n));
 const edges=blue.flatMap(s=>s.map((v,i)=>key(v,s[(i+1)%s.length])));
 const blueSet=new Set(edges);
 if(edges.length!==n||blueSet.size!==n||red.some(e=>blueSet.has(e))||!A.flat().every(([u,v])=>blueSet.has(key(u,v))))throw Error("invalid factors");
 if(blue.flat().length!==n||new Set(blue.flat()).size!==n||cuts.flat().includes(n-1))throw Error("invalid shore or protection");
 const O=[];
 for(let mask=0;mask<1<<A.length;mask++){
  const C=cuts.flatMap((x,i)=>mask>>i&1?x:[]),B=A.flatMap((x,i)=>mask>>i&1?x:[]);
  const adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!C.includes(i)){adj[i].push((i+1)%n);adj[(i+1)%n].push(i);}
  for(const [v,w] of B){adj[v].push(w);adj[w].push(v);}
  if(adj.some(a=>a.length!==2||new Set(a).size!==2))throw Error("not simple two regular");
  let c=0,seen=new Set();for(let v=0;v<n;v++)if(!seen.has(v)){++c;let Q=[v];seen.add(v);for(let w of Q)for(let u of adj[w])if(!seen.has(u)){seen.add(u);Q.push(u);}}
  let boundary=0;for(let i=0;i<A.length;i++)if((mask>>i&1)&&!(mask>>((i+1)%A.length)&1))boundary++;
  if(c!==1+2*boundary)throw Error("component count mismatch");
  O.push(c);
 }
 return O;
}
for(let s=3;s<=8;s++){const z=atomExample(s),r=check(z);console.log(JSON.stringify({s,n:z.n,checked:r.length,counts:s===3?r:undefined}));}
