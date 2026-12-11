// Run with Node.js. All distribution weights use exact BigInt fractions.
const results = (function replay() {
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
class Q {
 constructor(a,b=1) {a=BigInt(a);b=BigInt(b);const g=gcd(a<0n?-a:a,b);this.a=a/g;this.b=b/g;}
 add(q){return new Q(this.a*q.b+q.a*this.b,this.b*q.b)}
 neg(){return new Q(-this.a,this.b)}
 mul(a,b=1){return new Q(this.a*BigInt(a),this.b*BigInt(b))}
 eq(q){return this.a===q.a&&this.b===q.b}
 toString(){return `${this.a}/${this.b}`}
}
const insist=(x)=>{if(!x)throw Error("invalid certificate")}, zero=new Q(0), one=new Q(1);
const edge=(a,b)=>a<b?`${a},${b}`:`${b},${a}`, ends=e=>e.split(",").map(Number);
const circulant=(n,s)=>new Set(Array.from({length:n},(_,v)=>edge(v,(v+s)%n)));
const range=n=>Array.from({length:n},(_,i)=>i);
const c=n=>[circulant(n,1)];
const pet=new Set([...circulant(5,1),...Array.from(circulant(5,2),e=>edge(...ends(e).map(x=>x+5))),...range(5).map(x=>edge(x,x+5))]);
function* match(xs){if(!xs.length){yield [];return;}const [a,...rest]=xs;for(const b of rest)if(pet.has(edge(a,b)))for(const m of match(rest.filter(x=>x!==b)))yield [edge(a,b),...m];}
const pf=Array.from(match(range(10)),m=>new Set([...pet].filter(e=>!m.includes(e))));
insist(pf.length===6);
const hf=range(4).map(()=>new Set());
for(const lobe of range(4))for(const color of range(4)){
 const lo=1+lobe*9, special=edge(lo,lo+color+1);
 for(const e of circulant(9,color+1)){const f=edge(...ends(e).map(v=>v+lo));if(color!==lobe||f!==special)hf[color].add(f);}
 if(color===lobe){hf[color].add(edge(0,lo));hf[color].add(edge(0,lo+color+1));}
}
function degrees(es,n){const d=Array(n).fill(0);for(const e of es)for(const v of ends(e))d[v]++;return d;}
function data(fs){
 const all = new Set(fs.flatMap(f=>[...f]));
 const n = 1+Math.max(...[...all].flatMap(ends));
 const d = degrees(all,n)[0];
 insist(degrees(all,n).every(t=>t===d));
 for(const f of fs)insist(degrees(f,n).every(t=>t===2));
 for(const e of all)insist(fs.filter(f=>f.has(e)).length*d===2*fs.length);
 return [n,d,all];
}
function tour(n,es){
 const adj=range(n).map(()=>[]);
 for(const e of es){const [a,b]=ends(e);adj[a].push(b);adj[b].push(a);}
 const used=new Set(), stack=[0], done=[];
 while(stack.length){
  const a=stack.at(-1);
  while(adj[a].length&&used.has(edge(a,adj[a].at(-1))))adj[a].pop();
  if(!adj[a].length){done.push(stack.pop());continue;}
  const b=adj[a].pop();used.add(edge(a,b));stack.push(b);
 }
 insist(used.size===es.size&&done[0]===done.at(-1));
 return done.slice(0,-1);
}
function run(name, fs, gs, m, H){
 const [r,a,A]=data(fs),[s,b,B]=data(gs),n=r*s;
 insist(a+b===2*m);
 const delta=degrees(H,m)[0];
 insist(delta>0&&degrees(H,m).every(d=>d===delta));
 const p = new Q(delta,2*m*m+delta);
 const lift=(i,j,e)=>edge(...ends(e).map(x=>i===0?x*s+j:j*s+x));
 const all=new Set([[A,s],[B,r]].flatMap(([E,k],i)=>range(k).flatMap(j=>[...E].map(e=>lift(i,j,e)))));
 const w=[p.mul(a*s,2*(s-1)),p.mul(b*r,2*(r-1))];
 const atoms=[[new Set(),one.add(w[0].neg()).add(w[1].neg())]];
 insist(atoms[0][1].a>0n);
 for(const [i,[factors,k]] of [[fs,s],[gs,r]].entries()){
  for(const keep of range(k))for(const f of factors){
   const erased=new Set(range(k).filter(j=>j!==keep).flatMap(j=>[...f].map(e=>lift(i,j,e))));
   atoms.push([erased,w[i].mul(1,k*factors.length)]);
  }
 }
 return verify(name,all,n,m,H,p,atoms);
}
function verify(name,all,n,m,H,p,atoms){
 const marg=new Map([...all].map(e=>[e,zero])), vertex=range(n).map(()=>zero);
 let weight=zero, trial=0;
 for(const [erased,q] of atoms){
  weight=weight.add(q);
  for(const e of erased){insist(all.has(e));marg.set(e,marg.get(e).add(q));}
  const deg=degrees(erased,n), block=range(n).map(u=>{
   insist(deg[u]===0||deg[u]===2);
   if(!deg[u])return range(m).map(x=>[x]);
   vertex[u]=vertex[u].add(q);
   const d=ends([...H][(u+trial)%H.size]);if((u+trial)%2)d.reverse();
   return [d,...range(m).filter(x=>!d.includes(x)).map(x=>[x])];
  });
  const walk=tour(n,new Set([...all].filter(e=>!erased.has(e))));
  const cycle=walk.flatMap(u=>block[u].pop().map(j=>u*m+j));
  insist(cycle.length===n*m&&new Set(cycle).size===cycle.length&&block.every(x=>x.length===0));
  for(const [j,x] of cycle.entries()){
   const y=cycle[(j+1)%cycle.length],u=Math.floor(x/m),v=Math.floor(y/m);
   insist(u===v?H.has(edge(x%m,y%m)):all.has(edge(u,v)));
  }
  trial++;
 }
 insist(weight.eq(one)&&[...marg.values()].every(q=>q.eq(p))&&vertex.every(q=>q.eq(p.mul(m))));
 insist(one.add(p.neg()).mul(1,m*m).eq(p.mul(m,H.size)));
 return {name,schedules:atoms.length,edgeIdentities:all.size,vertexIdentities:n,p:p.toString()};
}
const two=[circulant(5,1),circulant(5,2)], complete5=new Set([...two[0],...two[1]]);
const cut = new Set(hf.flatMap(x=> [...x]).filter(e=>!ends(e).includes(0)));
const unseen = new Set(range(36).map(x=>x+1)), components=[];
while(unseen.size){
 const x=unseen.values().next().value,Q=[x];unseen.delete(x);
 for(const v of Q)for(const e of cut){const [a,b]=ends(e),y=a===v?b:b===v?a:0;if(unseen.delete(y))Q.push(y);}
 components.push(Q.length);
}
insist(components.length===4&&components.every(n=>n===9));
function prism(name,fs,m,H){
 const [n,d,G]=data(fs);
 insist(d===3&&2*m===d+1);
 const E0=new Set([...G]);
 const E1=new Set([...G].map(e=>edge(...ends(e).map(x=>x+n))));
 const rung=new Set(range(n).map(x=>edge(x,x+n)));
 const all=new Set([...E0,...E1,...rung]);
 const delta=degrees(H,m)[0], p=new Q(delta,2*m*m+delta);
 function connected(es){
  const seen=new Set([0]), queue=[0];
  for(const x of queue)for(const e of es){
   const [a,b]=ends(e), y=x===a?b:x===b?a:null;
   if(y!==null&&!seen.has(y)){seen.add(y);queue.push(y);}
  }
  return seen.size===n;
 }
 const rect=[];
 for(const F of fs){
  const M=[...G].filter(e=>!F.has(e)), valid=[];
  insist(degrees(M,n).every(d=>d===1));
  for(let mask=1;mask<2**M.length;mask++){
   const kept=M.filter((_,i)=>mask&(1<<i));
   if(connected([...F,...kept]))valid.push(kept);
  }
  const min=Math.min(...valid.map(K=>K.length)), best=valid.filter(K=>K.length===min);
  insist(min*d<=n);
  for(const K of best){
   const gone=M.filter(e=>!K.includes(e));
   const erased=new Set(gone.flatMap(e=>{
    const [x,y]=ends(e);return [e,edge(x+n,y+n),edge(x,x+n),edge(y,y+n)];
   }));
   rect.push([erased,new Q(1,fs.length*best.length)]);
  }
 }
 const q=rect.filter(([E])=>E.has(edge(0,n))).reduce((x,[,w])=>x.add(w),zero);
 const rectW=p.mul(q.b,q.a), horizW=p.mul(d-1);
 insist(q.a*BigInt(d)>=BigInt(d-2)*q.b);
 const atoms=[[new Set(),one.add(rectW.neg()).add(horizW.neg())]];
 insist(atoms[0][1].a>0n);
 for(const [E,w] of rect)atoms.push([E,w.mul(rectW.a,rectW.b)]);
 for(const F of fs)for(const shift of [0,n]){
  atoms.push([new Set([...F].map(e=>edge(...ends(e).map(x=>x+shift)))),horizW.mul(1,2*fs.length)]);
 }
 return verify(name,all,2*n,m,H,p,atoms);
}
const k4f=[
 new Set(["0,1","1,2","2,3","0,3"]),
 new Set(["0,1","1,3","2,3","0,2"]),
 new Set(["0,2","1,2","1,3","0,3"])
];
return [
 prism("Petersen prism with K2",pf,2,new Set(["0,1"])),
 prism("K4 prism with K2",k4f,2,new Set(["0,1"])),
 run("C3 square C4 with K2",c(3),c(4),2,new Set(["0,1"])),
 run("Petersen square Petersen with C3",pf,pf,3,circulant(3,1)),
 run("K5 square K5 with 2K2",two,two,4,new Set(["0,1","2,3"])),
 run("Hub square C3 with C5",hf,c(3),5,circulant(5,1)),
 run("Hub square C3 with K5",hf,c(3),5,complete5)
];
})();
console.log(JSON.stringify(results, null, 2));
