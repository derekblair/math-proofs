
function bits(m){const out=[];while(m){const b=m&-m;m^=b;out.push(31-Math.clz32(b));}return out;}
function pop(m){let c=0;while(m){m&=m-1;c++;}return c;}
const mix=x=>Math.imul(x^(x>>>16),1103515245)^Math.imul(x^(x>>>11),2654435761);
function colors(a){
 let c=a.map(pop);
 for(let t=0;t<3;t++){
  const h=c.map(mix);
  c=a.map((m,i)=>{let s=0,x=0;while(m){const b=m&-m;m^=b;const y=h[31-Math.clz32(b)];s=(s+y)|0;x^=y;}return mix(h[i]+Math.imul(s,2731)+Math.imul(x,8089));});
 }
 return c;
}
function isomorphic(a,b,c,d){
 const n=a.length, map=new Int8Array(n), opts=c.map(x=>d.reduce((m,y,i)=>x===y?m|(1<<i):m,0));
 if(opts.some(m=>!m))return false;
 const order=opts.map((m,i)=>i).sort((i,j)=>pop(opts[i])-pop(opts[j]));
 function visit(depth,used){
  if(depth===n)return true;
  const i=order[depth];let m=opts[i]&~used;
  candidate: while(m){
   const p=m&-m;m^=p;const j=31-Math.clz32(p);
   for(let h=0;h<depth;h++){const x=order[h],y=map[x];if(((a[i]>>x)&1)!==((b[j]>>y)&1))continue candidate;}
   map[i]=j;
   if(visit(depth+1,used|p))return true;
  }
  return false;
 }
 return visit(0,0);
}
function insert(d,a){
 const c=colors(a), k=c.slice().sort((x,y)=>x-y).join(",");
 let V=d.get(k);if(!V){V=[];d.set(k,V);}
 if(V.some(({a:b,c:h})=>isomorphic(a,b,c,h)))return;
 V.push({a,c});
}
function cycleAtLast(a,target){
 const n=a.length, root=n-1, all=(1<<n)-1;
 if(n*2<target)return false;
 const cache=new Set();
 function visit(x,seen,progress){
  const closing=1+((a[x]>>root)&1);
  if(progress+closing===target&&pop(seen)>=3)return true;
  if(progress+closing>=target+1 || progress+2*(n-pop(seen)+1)<target)return false;
  const key=(seen*n+x)*target+(progress-1);
  if(cache.has(key))return false;
  let m=all&~seen;
  while(m){
   const b=m&-m;m^=b;const y=31-Math.clz32(b),addition=1+((a[x]>>y)&1);
   if(progress+addition<target&&visit(y,seen|b,progress+addition))return true;
  }
  cache.add(key);return false;
 }
 for(let x=0;x<root;x++)if(visit(x,(1<<root)|(1<<x),1+((a[root]>>x)&1)))return true;
 return false;
}
function extend(old,target){
 const next=new Map(), raw=new Set();
 for(const a of old){
  const n=a.length, deck=[...a,0];
  for(let links=0;links<(1<<n);links++){
   for(let i=0;i<n;i++)deck[i]=a[i]|(((links>>i)&1)<<n);
   deck[n]=links;const key=String.fromCharCode(...deck);
   if(raw.has(key))continue;raw.add(key);
   if(!cycleAtLast(deck,target))insert(next,deck.slice());
  }
 }
 return [...next.values()].flat().map(x=>x.a);
}
