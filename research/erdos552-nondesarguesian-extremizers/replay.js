// Run with Node.js.
const ok=(condition,label)=>{if(!condition)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i);
const stats={divisionMaps:0,smallIncidences:0,punctures:0,classifiedLines:0,mixedUnionSets:0,witness:null};
const q=64,p=4,V=range(q);
function mul(a,b){let y=0;for(;b;b>>=1){if(b&1)y^=a;a<<=1;if(a&q)a^=67;}return y;}
function pow(a,n){let y=1;for(;n;n>>=1){if(n&1)y=mul(y,a);a=mul(a,a);}return y;}
ok(V.slice(1).every(x=>pow(x,63)===1),"field modulus");
const F=V.filter(x=>pow(x,p)===x), tr=V.map(x=>x^pow(x,4)^pow(x,16));
const T=(a,b)=>mul(a,b)^pow(mul(a,tr[b])^mul(b,tr[a]),2);
for(let m=1;m<q;m++){ok(new Set(V.map(x=>T(m,x))).size===q,"division");stats.divisionMaps++;}
const inv=V.map(y=>V.find(x=>T(1,x)===y)), slope=(m,x)=>inv[T(m,x)];
const a=slope(2,slope(4,2)),b=slope(4,slope(2,2));
ok(a!==b,"noncommuting spread");stats.witness=[2,4,2,a,b];
ok(F.every(x=>F.every(y=>T(x,y)===mul(x,y))),"field restriction");
const dirs=[...F,-1], point=(x,y)=>x*q+y, coords=z=>[Math.floor(z/q),z%q];
const direction=m=>m===-1?V.map(y=>[0,y]):V.map(x=>[x,T(m,x)]);
const affine=F.flatMap(x=>F.map(y=>point(x,y)));
const affineLines=dirs.flatMap(m=>F.map(b=>({m,b,points:affine.filter(u=>{
   const [x,y]=coords(u);return m===-1?x===b:y===(T(m,x)^b);
})})));
const lines=affineLines.concat([{m:-2,b:0,points:[]}]);
const inf=F.map(m=>q*q+m).concat([q*q+q]), points=[...affine,...inf];
function polarIndex(u){
 if(u<q*q){const [x,y]=coords(u);return lines.findIndex(l=>l.m===x&&l.b===y);}
 if(u<q*q+q)return lines.findIndex(l=>l.m===-1&&l.b===u-q*q);
 return lines.length-1;
}
function incidence(u,j){
 const l=lines[j];
 if(u<q*q)return l.points.includes(u);
 return l.m===-2||l.m===(u===q*q+q?-1:u-q*q);
}
let loops=0,twice=0;
for(const u of points)for(const v of points){
 const h=incidence(u,polarIndex(v));ok(h===incidence(v,polarIndex(u)),"polarity");
 if(h){if(u===v)loops++;else twice++;}
 stats.smallIncidences++;
}
ok(loops===p+1&&twice/2-(points.length-loops)===34,"order-four subplane score");
for(const puncture of points.filter(u=>u!==q*q+q)){
 const omittedLine=polarIndex(puncture), holes=new Set([puncture]);
 const free=dirs.filter((d,i)=>!holes.has(inf[i])&&lines[omittedLine].m!==d);
 const [horizontal,vertical,diagonal]=free;
 const H=direction(horizontal),W=direction(vertical), table=new Map();
 for(const x of V)for(const y of V){
   const u=point(H[x][0]^W[y][0],H[x][1]^W[y][1]);
   ok(!table.has(u),"axis decomposition");
   table.set(u,[x,y]);
 }
 const L=direction(diagonal).map(([x,y])=>table.get(point(x,y)));
 const Tinv=V.map(y=>L.find(pair=>pair[1]===y)[0]);
 const seed=affineLines.find(l=>l.m===diagonal&&l.points.every(u=>!holes.has(u))).points[0];
 const [sx,sy]=table.get(seed);
 const chart=u=>{const [x,y]=table.get(u);return [x^sx,Tinv[y^sy]];};
 const X=new Set(),Y=new Set();
 for(const [j,l] of affineLines.entries())if(j!==omittedLine){
   const [x,y]=chart(l.points.find(u=>!holes.has(u)));
   if(l.m===vertical) X.add(x);
   if(l.m===horizontal) Y.add(y);
 }
 ok(X.size===p&&[...Y].every(y=>X.has(y)),"grid coordinate sets");
 ok(V.filter(v=>[...X].every(x=>X.has(x^v))).length===p,"translation stabilizer");
 const grid=[...table.keys()].filter(u=>chart(u).every(z=>X.has(z)));
 ok(grid.length===p*p&&grid.every(u=>affine.includes(u)),"grid restoration");
 const byClass=new Map();
 for(const [j,l] of affineLines.entries())if(j!==omittedLine){
   const [u,v]=l.points.filter(x=>x!==puncture), [x,y]=coords(u), [z,w]=coords(v);
   const horizontalDelta=x^z, verticalDelta=y^w;
   const reconstructed=horizontalDelta===0?-1:V.find(m=>T(m,horizontalDelta)===verticalDelta);
   if(!byClass.has(l.m))byClass.set(l.m,reconstructed);
   ok(byClass.get(l.m)===reconstructed,"class unsplit");
   const common=grid.filter(t=>{
     const [a,b]=coords(t);
     return reconstructed===-1?a===x:(b^y)===T(reconstructed,a^x);
   });
   ok(common.length===p&&common.every(t=>l.points.includes(t)),"complete line");
   stats.classifiedLines++;
 }
 ok(new Set(byClass.values()).size===p+1,"all directions recovered");
 stats.punctures++;
}
const masks=affineLines.map(l=>l.points.reduce((k,u)=>k|(1<<affine.indexOf(u)),0));
const count=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
for(let a=0;a<20;a++)for(let b=a+1;b<20;b++)for(let c=b+1;c<20;c++)for(let d=c+1;d<20;d++){
 if(new Set([a,b,c,d].map(j=>affineLines[j].m)).size===1)continue;
 ok(count(masks[a]|masks[b]|masks[c]|masks[d])<=13,"mixed direction union loss");
 stats.mixedUnionSets++;
}
console.log(JSON.stringify(stats));
