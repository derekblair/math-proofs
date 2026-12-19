const assert=require("node:assert/strict");
const b=i=>1n<<BigInt(i);
function cycles(size,es,fn){
 const adj=Array.from({length:size},()=>[]);
 es.forEach(([u,v],j)=>{adj[u].push([v,j]);if(u!==v)adj[v].push([u,j]);});
 for(let s=0;s<size;s++){
  const start=b(s);
  function dfs(u,vs,ed,first,last,k){
   for(const [v,e] of adj[u]){
    const eid=b(e);if(ed&eid)continue;
    if(v===s){if(k===0||first<e)fn(vs,ed|eid);continue;}
    if(v>s&&!(vs&b(v)))dfs(v,vs|b(v),ed|eid,k===0?e:first,e,k+1);
   }
  }
  dfs(s,start,0n,-1,-1,0);
 }
}
function dom(es,vs){return es.every(([a,c])=>vs&(b(a)|b(c)));}
function graph(w){
 const n=w.length,m=n/3,E=w.map((_,i)=>[i,(i+1)%n]).concat(w.map((x,i)=>[i,n+x]));
 return [n+m,E];
}
function classify(w,marked){
 const n=w.length,[oldN,E]=graph(w),newCenter=oldN+3,A=[],path=[];
 const use=new Map(marked.map((i,j)=>[i,j]));
 for(let j=0;j<E.length;j++){
   const [x,y]=E[j],k=use.get(j);
   if(k===undefined){path[j]=[A.length];A.push([x,y]);}
   else {const a=oldN+k;path[j]=[A.length,A.length+1];A.push([x,a],[a,y]);}
 }
 const spokes=marked.map((_,j)=>{const z=A.length;A.push([oldN+j,newCenter]);return z;});
 const whole=new Set(),categories=[0,0,0,0];
 cycles(oldN+4,A,(vs,mask)=>{if(dom(A,vs))whole.add(mask);});
 const copy=new Set();
 function expand(mask){
   let out=0n;
   for(let j=0;j<E.length;j++)if(mask&b(j))for(const a of path[j])out|=b(a);
   return out;
 }
 const M=marked.reduce((v,j)=>v|b(j),0n);
 cycles(oldN,E,(vs,es)=>{if((es&M)===M&&dom(E,vs)){copy.add(expand(es));categories[0]++;}});
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
   const p=marked[i],q=marked[j],third=3-i-j,t=marked[third];
   for(const u of [0,1])for(const v of [0,1]){
      const ix=E.map((_,j)=>j).filter(j=>j!==p&&j!==q),J=ix.map(j=>E[j]);
      const artificial=J.length;J.push([E[p][u],E[q][v]]);
      cycles(oldN,J,(vs,es)=>{
        if(!(es&b(artificial))||!dom(E,vs))return;
        let sel=0n;for(let z=0;z<ix.length;z++)if(es&b(z))sel|=b(ix[z]);
        if(!(sel&b(t))&&(! (vs&b(E[t][0]))||!(vs&b(E[t][1]))))return;
        const big=expand(sel)|b(path[p][u])|b(path[q][v])|b(spokes[i])|b(spokes[j]);
        assert(!copy.has(big));copy.add(big);
        categories[(sel&b(t))?1:2]++;if(E[p][u]===E[q][v])categories[3]++;
      });
   }
 }
 assert.equal(whole.size,copy.size);for(const x of whole)assert(copy.has(x));
 return categories;
}
let seed=321;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>13)%n;}
const hist=[0,0,0,0];let words=0,adjacent=0;
for(const n of [3,6,9,12,15])for(let f=0;f<25;f++){
 const w=Array.from({length:n},(_,i)=>i%(n/3));
 for(let i=n-1;i>0;i--){const j=rnd(i+1);[w[i],w[j]]=[w[j],w[i]];}
 const sel=new Set();while(sel.size<3)sel.add(rnd(n));
 if([...sel].some(i=>sel.has((i+1)%n)))adjacent++;
 const x=classify(w,[...sel]);x.forEach((y,i)=>hist[i]+=y);words++;
}
console.log({words,adjacent,hist});