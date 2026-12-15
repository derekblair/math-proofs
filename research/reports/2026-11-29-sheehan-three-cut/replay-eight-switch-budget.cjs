'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
function build(r, triples){
  // Mandatory resource blocks each have enclosing red cuts.
  const names=seq(triples.length).map(t=>['ref',t].join(':'));
  const group=triples.map((tr,t)=>[['ref',t].join(':'),...tr.map(u=>['inc',t,u].join(':'))]);
  for(let u=0;u<3*r;u++){
    const a='lo:'+u,b='hi:'+u;
    names.push(a,...triples.flatMap((t,i)=>t.includes(u)?['inc:'+i+':'+u]:[]),b);
    group.push([a,b]);
  }
  const index=new Map(names.map((s,i)=>[s,i])), q=names.length,n=4*q;
  const owner=Array(q), target=Array(q), switchEdges=group.map((g,k)=>g.map((x,j)=>{
    const i=index.get(x),h=index.get(g[(j+1)%g.length]);owner[i]=k;target[h]=i;
    return [4*i+1,4*h];
  }));
  const H=seq(n).map(i=>[i,(i+1)%n]), blue=switchEdges.flat();
  // Fill the active perfect matching by avoiding the red and switch partners.
  const M=new Map;
  function augment(i,seen){
    for(let j=0;j<q;j++)if(j!==i&&target[i]!==j&&!seen.has(j)){
      seen.add(j);
      if(!M.has(j)||augment(M.get(j),seen)){M.set(j,i);return true}
    }
    return false;
  }
  for(let i=0;i<q;i++)assert(augment(i,new Set));
  for(const [j,i] of M)blue.push([4*i,4*j+1]);
  for(let i=0;i<q;i++)for(const d of [1,2])blue.push([4*i+2,4*((i+d)%q)+3]);
  assert.equal(new Set(H.concat(blue).map(([a,b])=>[Math.min(a,b),Math.max(a,b)].join(','))).size,2*n);
  assert(H.concat(blue).every(([a,b])=>(a+b)%2===1));
  const val=Array(n).fill(0);for(const [a,b] of H.concat(blue)){val[a]++;val[b]++}assert(val.every(d=>d===4));
  return {H,switchEdges,owner,n,q};
}
function components(n,E){
  const a=seq(n).map(()=>[]);
  for(const [u,v] of E){a[u].push(v);a[v].push(u)}
  assert(a.every(x=>x.length===2));
  const seen=new Set;let c=0;
  for(let i=0;i<n;i++)if(!seen.has(i)){
    const queue=[i];seen.add(i);c++;
    for(const x of queue)for(const y of a[x])if(!seen.has(y)){seen.add(y);queue.push(y)}
  }
  return c;
}
let rng=11229419;const random=m=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)>>>8)%m;
let instances=0,subsets=0,yes=0,no=0,boundary=0,multiple=0;
for(let r=1;r<=4;r++)for(let it=0;it<120;it++){
  const td=it%3===0?seq(r).map(i=>[i,r+i,2*r+i]):[],seen=new Set(td.map(t=>t.join(',')));
  for(let j=0;j<1+it%12;j++){
    const x=seq(3).map(i=>i*r+random(r)),k=x.join(',');
    if(!seen.has(k)){td.push(x);seen.add(k)}
  }
  const {H,switchEdges,owner,n}=build(r,td), t=td.length;
  function choose(mask){
    const sel=x=>x>=t||Boolean(mask&(1<<x));
    return H.filter(([u])=>u%4!==0||!sel(owner[u/4])).concat(switchEdges.flatMap((g,i)=>sel(i)?g:[]));
  }
  assert.equal(components(n,choose(0)),3*r+1);boundary++;
  let matches=0;
  for(let s=0;s<(1<<t);s++){
    const selected=td.filter((_,i)=>s&(1<<i));if(selected.length>r)continue;
    const use=selected.flat(),exact=use.length===3*r&&new Set(use).size===3*r;
    const c=components(n,choose(s));
    assert.equal(c===1,exact);subsets++;
    if(exact)matches++;
  }
  instances++;if(matches)yes++;else no++;if(matches>1)multiple++;
}
console.log({instances,subsets,yes,no,boundary,multiple});
