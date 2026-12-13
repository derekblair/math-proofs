// Run with Node.js.
const check=(ok,label)=>{if(!ok)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i);
const result={scalar:0,fixtures:0,markedMissingIncidences:0,restoredBadGridRows:0,
  testedDirectionRows:0,replacementGaps:0};
for(let p=64;p<=1024;p+=2)for(let b=0;b<=p/2;b++){
 const left=3*(2*p*p-12*p-3), right=2*((4*p+2)*b)+(p+1);
 check(left>right,"positive absolute excess at most two");
 result.scalar++;
}
let seed=6299;
function rnd(n){seed=(Math.imul(seed,1103515245)+12345)>>>0;return (seed>>>8)%n;}
function verify(q,poly,p){
 function mul(a,b){let z=0;for(;b;b>>=1){if(b&1)z^=a;a<<=1;if(a&q)a^=poly;}return z;}
 const V=range(q), inv=V.map(x=>V.find(y=>mul(x,y)===1)), div=(a,b)=>mul(a,inv[b]);
 function pow(x,k){let y=1;for(let j=0;j<k;j++)y=mul(y,x);return y;}
 const F=V.filter(x=>pow(x,p)===x), dirs=[...F,-1];
 check(F.length===p,"base field");
 const pts=F.flatMap(x=>F.map(y=>[x,y]));
 const blocks=dirs.map(m=>F.map(b=>({m,b,ids:range(pts.length).filter(i=>{
   const [x,y]=pts[i];return m<0?x===b:y===(mul(m,x)^b);
 }),errors:new Set()})));
 for(let t=0;t<100;t++){
   let a,b,c,d,det;do{a=rnd(q);b=rnd(q);c=rnd(q);d=rnd(q);det=mul(a,d)^mul(b,c);}while(!det);
   b=div(b,det);d=div(d,det);
   const image=pts.map(([x,y])=>[mul(a,x)^mul(b,y),mul(c,x)^mul(d,y)]);
   for(const block of blocks)for(const l of block)l.errors.clear();
   const exclude=new Set(range(dirs.length).filter(i=>i%5===t%5));
   const free=range(dirs.length).filter(i=>!exclude.has(i));
   for(let j=0;j<dirs.length;j++){
     for(let count=0;count<1+Number(exclude.has(j));count++){
       const l=blocks[j][rnd(p)];l.errors.add(l.ids[rnd(p)]);
     }
   }
   const [hx,vy,slope]=free;
   function genuine(block,bad=new Set()){
     return block.find(line=>!line.errors.size&&line.ids.every(v=>!bad.has(v)));
   }
   function axis(line){const [u,v]=line.ids.slice(0,2).map(i=>image[i]);return [u[0]^v[0],u[1]^v[1]];}
   const [lx,ly]=axis(genuine(blocks[hx])),[mx,my]=axis(genuine(blocks[vy])), D=mul(lx,my)^mul(ly,mx);
   const chart=([x,y])=>[div(mul(x,my)^mul(y,mx),D),div(mul(lx,y)^mul(ly,x),D)];
   const gridBad=new Set([...blocks[hx],...blocks[vy]].flatMap(l=>[...l.errors]));
   const third=genuine(blocks[slope],gridBad);check(third,"intact third class line");
   const [o,w]=third.ids.slice(0,2).map(i=>chart(image[i])), slip=div(o[1]^w[1],o[0]^w[0]);
   const normal=pt=>{const [x,y]=chart(pt);return [x^o[0],div(y^o[1],slip)];};
   const K=new Set(blocks[vy].map(l=>normal(image[l.ids.find(i=>!l.errors.has(i))])[0]));
   const Y=new Set(blocks[hx].map(l=>normal(image[l.ids.find(i=>!l.errors.has(i))])[1]));
   check(K.size===p&&[...Y].every(y=>K.has(y)),"full grid recovery");
   check(V.filter(t=>[...K].every(x=>K.has(x^t))).length===p,"additive recovery");
   const multipliers=V.filter(m=>[...K].every(x=>K.has(mul(m,x))));
   check(multipliers.length===p&&multipliers.every(m=>F.includes(m)),"scalar recovery");
   for(const dir of free){
     const line=genuine(blocks[dir],gridBad);check(line,"intact direction line");
     const [u,v]=line.ids.slice(0,2).map(i=>normal(image[i]));
     if(u[0]!==v[0])check(multipliers.includes(div(u[1]^v[1],u[0]^v[0])),"direction");
     result.testedDirectionRows++;
   }
   for(const i of gridBad)check(normal(image[i]).every(z=>K.has(z)),"reinsert corrupted row");
   result.restoredBadGridRows+=gridBad.size;
   result.markedMissingIncidences+=blocks.flat().reduce((s,l)=>s+l.errors.size,0);
   result.fixtures++;
 }
 // Replace an inner absolute point by an outside absolute in the standard subplane.
 const P=pts.map(([x,z])=>[x,1,z]).concat(F.map(z=>[1,0,z]),[[0,0,1]]);
 const old=P.filter(x=>!(x[0]===1&&x[1]===0&&x[2]===0));
 const outer=V.find(x=>!F.includes(x));old.push([1,0,outer]);
 function score(set){
   let e=0;for(let i=0;i<set.length;i++)for(let j=i+1;j<set.length;j++){
     const a=set[i],b=set[j];
     if((mul(a[0],b[2])^mul(a[2],b[0])^mul(a[1],b[1]))===0)e++;
   }
   return e-set.filter(a=>a[1]).length;
 }
 check(score(P)===(p**3+p)/2&&score(P)-score(old)===p-1,"perturbed set score");
 result.replacementGaps++;
}
verify(64,67,8);
verify(256,283,16);
console.log(JSON.stringify(result));
