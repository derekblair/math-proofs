/* Exact integer replay of batched right-prefix spectrum pruning on fixed-weight slices. */
const hw=x=>{let a=0;while(x){x&=x-1;a++;}return a};
const val=(a,x)=>a.reduce((s,w,i)=>s+((x>>i&1)?w:0n),0n);
const pow=(a,j)=>a**BigInt(j);
const stats={fixtures:0,queries:0,rightVisits:0,slicePoints:0,exceptions:0,differences:0,discoveryWitnesses:0};
function step(p,d){const q=Array(p.length+1).fill(0n);for(let i=0;i<p.length;i++){q[i]-=p[i]*d;q[i+1]+=p[i];}return q;}
function run(a,b,t,gates,T,cases){
 const P=1<<a,Q=1<<b,m=gates.length,k=Math.max(1,...cases.map(v=>v.length)),bound=2*k;
 const U=Array.from({length:P},(_,x)=>gates.map(g=>val(g.x,x)-g.b));
 const V=Array.from({length:Q},(_,y)=>gates.map(g=>val(g.y,y)));
 const go=(x,y)=>gates.reduce((u,g,j)=>u+(U[x][j]+V[y][j]>=0n?g.w:0n),0n);
 const Y=Array.from({length:Q},(_,y)=>y),X=Array.from({length:P},(_,x)=>x).filter(x=>0<=t-hw(x)&&t-hw(x)<=b);
 const proof=[new Map([[0,1n]])];for(let l=1;l<=bound;l++){
   const p=new Map();for(const [s,w]of proof.at(-1))for(let j=0;j<m;j++){const h=s|(1<<j);p.set(h,(p.get(h)??0n)+w*gates[j].w);}
   proof.push(p);
 }
 const support=[...new Set(proof.flatMap(d=>[...d.keys()]))];
 const energyPoly=cases.map(ds=>ds.concat(ds).reduce(step,[1n]));
 const M=Array(P),out=Array.from({length:P},()=>[]),counts=Array(b+1).fill(0),vol=Array(b+1).fill(0);
 function batch(prefix,l,rows,tracked=true){
  if(tracked){counts[l]+=rows.length;vol[l]+=1<<(b-l);stats.queries+=rows.length;stats.rightVisits+=1<<(b-l);}
  const yGroup=new Map();
  for(let y=prefix;y<Q;y+=1<<l){const z=hw(y),a=yGroup.get(z)??[];a.push(y);yGroup.set(z,a);}
  const R=new Map();
  for(const x of rows){
   const ys=yGroup.get(t-hw(x))??[],cs=new Map();
   for(const s of support){let k=0;for(const y of ys){
    let ok=true;for(let j=0;j<m;j++)if(s>>j&1 && U[x][j]+V[y][j]<0n){ok=false;break;}
    if(ok)k++;
   }cs.set(s,BigInt(k));}
   const mm=proof.map(p=>[...p].reduce((z,[s,w])=>z+w*cs.get(s),0n));
   if(mm.some((w,j)=>w!==ys.reduce((z,y)=>z+pow(go(x,y),j),0n)))throw Error("moment identity");
   R.set(x,mm);
  }return R;
 }
 function visit(prefix,l,rows){
  const mm=batch(prefix,l,rows);
  const nxt=[];
  for(const x of rows){
   const r=mm.get(x);if(!l)M[x]=r.slice();
   const e=energyPoly[x].reduce((z,w,j)=>z+w*r[j],0n);
   if(e<0n)throw Error("energy sign");
   if(e){if(l===b){if(hw(prefix)+hw(x)!==t)throw Error("quota");out[x].push([prefix,go(x,prefix)]);}else nxt.push(x);}
  }
  if(nxt.length){visit(prefix,l+1,nxt);visit(prefix|1<<l,l+1,nxt);}
 }
 visit(0,0,X);
 let exact=0,want=0,all=0,E=0;
 for(const x of X){
  const D=cases[x],r=M[x],bad=out[x],ys=Y.filter(y=>hw(y)+hw(x)===t);
  const literal=ys.filter(y=>!D.includes(go(x,y)));
  if(literal.length!==bad.length||literal.some(y=>!bad.some(e=>e[0]===y)))throw Error("reported support");
  E+=bad.length;all+=ys.length;
  want+=ys.filter(y=>go(x,y)>=T).length;
  const C=r.map((w,j)=>w-bad.reduce((z,[_,v])=>z+pow(v,j),0n));
  let core=0n;
  for(const d of D){let p=[1n],den=1n;for(const v of D)if(v!==d){p=step(p,v);den*=d-v;}
   const u=p.reduce((z,w,j)=>z+w*C[j],0n);if(u%den!==0n||u/den<0n)throw Error("Lagrange residue");
   core+=u/den;if(d>=T)exact+=Number(u/den);
  }
  if(core+BigInt(bad.length)!==r[0])throw Error("mass");
  exact+=bad.filter(([_,v])=>v>=T).length;
 }
 if(counts.some((v,l)=>v>(l?2*E:P))||vol.some(v=>v>Q)||want!==exact)throw Error("batch bound or count");
 // Find a first new witness per row, with one current prefix per row at each depth.
 let chosen=new Map(X.filter(x=>out[x].length).map(x=>[x,0]));
 for(let l=0;l<b;l++){
  const group=new Map();for(const [x,p]of chosen){if(!group.has(p))group.set(p,[]);group.get(p).push(x);}
  for(const [p,rows]of group){
   const v=batch(p,l+1,rows,false);
   for(const x of rows){const e=energyPoly[x].reduce((z,w,j)=>z+w*v.get(x)[j],0n);if(!e)chosen.set(x,p|1<<l);}
  }
 }
 for(const [x,y]of chosen){if(!out[x].some(z=>z[0]===y))throw Error("first witness");stats.discoveryWitnesses++;}
 stats.fixtures++;stats.slicePoints+=all;stats.exceptions+=E;stats.differences+=counts.reduce((a,b)=>a+b,0);
}
let sd=99331;const rnd=n=>((sd=(Math.imul(sd,1664525)+1013904223)>>>0)>>>8)%n;
for(let a=2;a<=5;a++)for(let b=2;b<=5;b++)for(let w=0;w<4;w++){
 const n=a+b,t=w%2?n>>1:rnd(n+1), m=3+rnd(4), amp=w===3?1n<<82n:1n;
 const g=Array.from({length:m},()=>({x:Array.from({length:a},()=>BigInt(rnd(11)-5)),y:Array.from({length:b},()=>BigInt(rnd(11)-5)),b:BigInt(rnd(15)-7),w:BigInt(rnd(13)-6)*amp}));
 const cases=Array.from({length:1<<a},(_,x)=>{
  const freq=new Map();for(let y=0;y<1<<b;y++)if(hw(x)+hw(y)===t){
   const u=g.reduce((z,h)=>z+(val(h.x,x)+val(h.y,y)>=h.b?h.w:0n),0n);freq.set(u,(freq.get(u)??0)+1);
  }return [...freq.entries()].sort((x,y)=>y[1]-x[1]).slice(0,1+rnd(3)).map(x=>x[0]);
 });run(a,b,t,g,BigInt(rnd(13)-6)*amp,cases);
}
for(let a=2;a<=5;a++){
 const z=Array.from({length:a},(_,i)=>3n**BigInt(i)),B=z.reduce((a,b)=>a+b,0n),O=z.map(()=>0n);
 const g=[{x:z,y:z,b:B,w:2n},{x:z.map(x=>-x),y:z.map(x=>-x),b:-B,w:2n},{x:O,y:O,b:0n,w:-2n},...z.map((_,i)=>({x:O.map((x,j)=>i===j?1n:x),y:O,b:1n,w:4n<<BigInt(i)})),{x:O,y:O.map((x,i)=>i?x:1n),b:1n,w:1n}];
 run(a,a,a,g,9n,Array.from({length:1<<a},(_,i)=>[4n*BigInt(i),4n*BigInt(i)+1n]));
}
console.log(JSON.stringify(stats));