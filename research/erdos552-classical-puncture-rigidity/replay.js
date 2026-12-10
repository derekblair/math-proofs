// Run with Node.js.
const check=(v,label)=>{if(!v)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i), key=(x,y)=>x+","+y;
const stats={fixtures:0,oldAffines:0,missingAffines:0,oldDirections:0,missingInfinityLines:0,polarityFixtures:0,orbitChecks:0};
let seed=29261;
function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function flow(q,poly,p){
 function mul(a,b){let c=0;for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&q)a^=poly;}return c;}
 const full=range(q), inv=full.map(x=>full.find(y=>mul(x,y)===1)), div=(a,b)=>mul(a,inv[b]);
 function pow(x,k){let y=1;for(let j=0;j<k;j++)y=mul(y,x);return y;}
 const sub=full.filter(x=>pow(x,p)===x), directions=[...sub,-1];
 check(sub.length===p,"subfield dimensions");

 const affineOrbit=new Set(), absoluteOrbit=new Set();
 for(const a of sub)for(const b of sub)for(const c of sub)for(const d of sub){
   if((mul(a,d)^mul(b,c))!==1)continue;
   affineOrbit.add(key(a,c));
   absoluteOrbit.add(a===0?-1:div(c,a));
 }
 check(affineOrbit.size===p*p-1&&absoluteOrbit.size===p+1,"two nontrivial one-point orbits");
 stats.orbitChecks++;
 const vectors=sub.flatMap(x=>sub.map(y=>[x,y])), affineN=p*p;
 const blocks=directions.flatMap(m=>sub.map(b=>({m,b,indices:range(affineN).filter(i=>{
   const [x,y]=vectors[i];return m===-1?x===b:y===(mul(m,x)^b);
 })})));
 blocks.push({m:-2,b:0,indices:[]});
 function omittedPolar(i){
   if(i>=affineN)return blocks.findIndex(l=>l.m===directions[i-affineN]&&l.b===0);
   const [x,z]=vectors[i];
   if(!x&&!z)return blocks.length-1;
   if(!x)return blocks.findIndex(l=>l.m===-1&&l.b===inv[z]);
   return blocks.findIndex(l=>l.m===div(z,x)&&l.b===inv[x]);
 }
 for(let trial=0;trial<80;trial++){
   const s=1+pick(p/2-1), matched=trial%2===0;
   const omitted=new Set(trial%4===0?[0]:[]);
   while(omitted.size<s)omitted.add(pick(affineN+p+1));
   const missingLines=new Set(matched?[...omitted].map(omittedPolar):trial%4===1?[blocks.length-1]:[]);
   while(missingLines.size<s)missingLines.add(pick(blocks.length));
   const N=[...omitted].filter(i=>i<affineN);
   const all=[...missingLines];
   let a,b,c,d,det;
   do {a=pick(q);b=pick(q);c=pick(q);d=pick(q);det=mul(a,d)^mul(b,c);}while(!det);
   if(matched){b=div(b,det);d=div(d,det);}
   const tx=matched?0:pick(q),ty=matched?0:pick(q);
   const images=vectors.map(([x,y])=>[mul(a,x)^mul(b,y)^tx,mul(c,x)^mul(d,y)^ty]);
   const good=directions.filter((m,j)=>!omitted.has(affineN+j)&&
     !all.some(idx=>blocks[idx].m===m));
   check(good.length>=3,"three complete directions");
   const [hor,ver,diag]=good;
   function intact(m){
     return blocks.find((l,i)=>l.m===m&&!missingLines.has(i)&&l.indices.every(v=>!omitted.has(v)));
   }
   function axis(block){
     const [u,v]=block.indices.filter(i=>!omitted.has(i)).map(i=>images[i]);
     return [u[0]^v[0],u[1]^v[1]];
   }
   const [Hx,Hy]=axis(intact(hor)),[Vx,Vy]=axis(intact(ver)), D=mul(Hx,Vy)^mul(Hy,Vx);
   const coord=([x,y])=>[div(mul(x,Vy)^mul(y,Vx),D),div(mul(Hx,y)^mul(Hy,x),D)];
   const [o,w]=intact(diag).indices.slice(0,2).map(i=>coord(images[i]));
   const diagSlope=div(o[1]^w[1],o[0]^w[0]);
   const normalize=z=>{const [x,y]=coord(z);return [x^o[0],div(y^o[1],diagSlope)];};
   const K=new Set(blocks.filter(l=>l.m===ver).map(l=>normalize(images[l.indices.find(i=>!omitted.has(i))])[0]));
   const Y=new Set(blocks.filter(l=>l.m===hor).map(l=>normalize(images[l.indices.find(i=>!omitted.has(i))])[1]));
   check(K.size===p&&[...Y].every(x=>K.has(x))&&K.has(0),"equal coordinate grids");
   const stabilizer=full.filter(t=>[...K].every(x=>K.has(x^t)));
   check(stabilizer.length===p,"additive stabilizer");
   const F=full.filter(m=>[...K].every(x=>K.has(mul(m,x))));
   check(F.length===p&&F.every(i=>sub.includes(i)),"recovered scalar field");
   const complete=new Set(images.map(point=>key(...normalize(point))));
   check(complete.size===p*p&&[...K].every(x=>[...K].every(y=>complete.has(key(x,y)))),"all missing affines recovered");
   for(let j=0;j<directions.length;j++)if(!omitted.has(affineN+j)){
     const line=intact(directions[j]);check(line,"old direction has fully old line");
     const [f,g]=line.indices.slice(0,2).map(i=>normalize(images[i]));
     if(f[0]!==g[0])check(F.includes(div(f[1]^g[1],f[0]^g[0])),"old direction restored");
     stats.oldDirections++;
   }
   if(matched){
     check((mul(a,d)^mul(b,c))===1&&tx===0&&ty===0,"ambient polarity action");
     for(const [x,y] of images)for(const [v,w] of images){
       const before=(mul(x,w)^mul(y,v))===1;
       const ux=div(mul(d,x)^mul(b,y),1),uy=mul(c,x)^mul(a,y);
       const vx=mul(d,v)^mul(b,w),vy=mul(c,v)^mul(a,w);
       check(before===((mul(ux,vy)^mul(uy,vx))===1),"recover induced polarity");
     }
     stats.polarityFixtures++;
   }
   stats.fixtures++;stats.oldAffines+=affineN-N.length;stats.missingAffines+=N.length;
   if(missingLines.has(blocks.length-1))stats.missingInfinityLines++;
 }
}
flow(16,19,4);
flow(64,67,4);
flow(64,67,8);
console.log(JSON.stringify(stats));
