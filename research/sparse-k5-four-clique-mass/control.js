const assert=require("node:assert/strict"),V=Array.from({length:8},(_,i)=>i),R=V.slice(0,5),K=R.flatMap(i=>R.filter(j=>j>i).map(j=>[i,j])),idx=new Map(K.map((p,i)=>[p.join(),i]));
let fixtures=0,comparisons=0,nonzero=[0,0],listChecks=0,positiveCells=0,numericZeroAssignments=0,lowFirstBranches=new Set();
const edge=(a,b)=>a<b?a+","+b:b+","+a;
for(let seed=1;seed<=40;seed++){
 let z=seed;const rng=()=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z>>>24;},F=V.map(()=>V.map(()=>false));
 for(const a of V)for(const b of V)if(a<b)F[a][b]=F[b][a]=(seed%4===0||rng()%5!==0);
 const E=V.flatMap(a=>V.filter(b=>b>a&&F[a][b]).map(b=>[a,b])),count=new Map();
 let Q=0;
 for(const a of V)for(const b of V)if(b>a&&F[a][b])for(const c of V)if(c>b&&F[a][c]&&F[b][c])for(const d of V)if(d>c&&F[a][d]&&F[b][d]&&F[c][d])Q++;
 for(const [a,b] of E)count.set(edge(a,b),E.filter(([c,d])=>F[a][c]&&F[b][c]&&F[a][d]&&F[b][d]).length);
 assert.equal([...count.values()].reduce((a,b)=>a+b,0),6*Q);
 const W=K.map(()=>V.map(()=>V.map(()=>rng()%5-2))),u=R.map(()=>V.map(()=>rng()%5-2));
 const w=(i,j,a,b)=>i<j?W[idx.get([i,j].join())][a][b]:W[idx.get([j,i].join())][b][a];
 for(const D of [R.map(()=>V),R.map(i=>V.filter(x=>x!==((i+seed)%8)))]){
  const X=[...new Set(D.flat())].sort((a,b)=>a-b),im=[];
  function value(){return u.reduce((p,v,i)=>p*v[im[i]],1)*K.reduce((p,[i,j])=>p*w(i,j,im[i],im[j]),1);}
  let ref=0;function direct(i){if(i===5){let t=value();if(!t)numericZeroAssignments++;ref+=t;return;}for(const a of D[i])if(im.slice(0,i).every(b=>F[a][b])){im[i]=a;direct(i+1);}}direct(0);
  const P=E.map(([a,b])=>X.map(c=>+(F[a][c]&&F[b][c])));
  fixtures++;
  for(const threshold of [1,3,7,16])for(const chunk of [1,3,5]){
   const lists=E.map(()=>[]),isHigh=(a,b)=>F[a][b]&&(count.get(edge(a,b))>=threshold);
   for(let start=0;start<X.length;start+=chunk){
    const S=X.slice(start,start+chunk);
    // Each literal masked output below is one entry of P[:,S]Adj[S,:].
    for(let i=0;i<E.length;i++)if(!isHigh(...E[i]))for(let k=0;k<X.length;k++)if(P[i][k]){
     let m=0;for(const d of S)m+=P[i][X.indexOf(d)]*Number(F[d][X[k]]);
     if(!m)continue;positiveCells++;
     for(const d of S)if(P[i][X.indexOf(d)]&&F[d][X[k]]&&X[k]<d)lists[i].push([X[k],d]);
    }
   }
   for(let i=0;i<E.length;i++){
    const [a,b]=E[i],expected=isHigh(a,b)?[]:E.filter(([c,d])=>X.includes(c)&&X.includes(d)&&F[a][c]&&F[b][c]&&F[a][d]&&F[b][d]);
    const f=a=>a.map(p=>p.join()).sort();
    assert.deepEqual(f(lists[i]),f(expected));listChecks++;
   }
   let high=0;function h(i){if(i===5){high+=value();return;}for(const a of D[i])if(im.slice(0,i).every(b=>isHigh(a,b))){im[i]=a;h(i+1);}}h(0);
   let low=0;
   for(let k=0;k<K.length;k++){
     const [i,j]=K[k],rest=R.filter(x=>x!==i&&x!==j);let thisPin=0;
     for(let p=0;p<E.length;p++)if(!isHigh(...E[p]))for(const [a,b] of [E[p],E[p].slice().reverse()]){
      if(!D[i].includes(a)||!D[j].includes(b))continue;im[i]=a;im[j]=b;
      const [v,w,x]=rest,L=new Set(lists[p].map(e=>edge(...e)));
      for(const c of D[v])for(const d of D[w])if(L.has(edge(c,d)))for(const e of D[x])if(L.has(edge(c,e))&&L.has(edge(d,e))){
       im[v]=c;im[w]=d;im[x]=e;
       if(!K.slice(0,k).every(([r,s])=>isHigh(im[r],im[s])))continue;
       thisPin+=value();
      }
     }
     low+=thisPin;if(thisPin)lowFirstBranches.add(k);
   }
   assert.equal(low+high+0,ref+0);nonzero[0]+=(low!==0);nonzero[1]+=(high!==0);comparisons++;
  }
 }
}
assert(nonzero.every(Boolean)&&lowFirstBranches.size===10&&positiveCells&&numericZeroAssignments);
console.log(JSON.stringify({fixtures,comparisons,nonzeroLowHigh:nonzero,listChecks,positiveCells,numericZeroAssignments,lowFirstBranches:lowFirstBranches.size}));
