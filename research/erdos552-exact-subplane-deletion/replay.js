// Run with Node.js.
const check=(v,label)=>{if(!v)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i), sum=a=>a.reduce((s,x)=>s+x,0);
const stats={scalarRows:0,subsetRows:0,incidencePairs:0,equalityRows:0,subplanes:0,basisOrbit:0};
for(let p=4;p<=600;p++)for(let t=1;t<=2*p+1;t++){
 const a=p+1+t, K=2*p+1-t, lhs=2*(p*p-t)-K;
 check(lhs>0&&lhs*lhs*t>4*a*K,"nucleus arithmetic");
 if(t<=2){
   const other=2*(p*p-t)-(2*p+1);
   check(other>0&&other*other*t>4*a*(2*p+1),"no nucleus arithmetic");
 }
 stats.scalarRows++;
}
let seed=254763;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function field(q,modulus){
 function mul(a,b){
   let c=0;for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&q)a^=modulus;}
   return c;
 }
 let pts=[];
 for(const x of range(q))for(const z of range(q))pts.push([x,1,z]);
 for(const z of range(q))pts.push([1,0,z]);
 pts.push([0,0,1]);
 const adjacent=(a,b)=>(mul(a[0],b[2])^mul(a[2],b[0])^mul(a[1],b[1]))===0;
 return {pts,adjacent,mul};
}
function examine(ambient,S,p){
 const {adjacent,pts}=ambient, r=S.length, abs=S.filter(v=>pts[v][1]===0);
 const A=S.map(v=>S.map(w=>Number(adjacent(pts[v],pts[w]))));
 const d=A.map(sum), D=sum(d), deficiency=r*(p+1)-D;
 let U=0, across=0;
 for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){
   let codeg=0;
   for(let k=0;k<r;k++)codeg+=A[i][k]*A[j][k];
   check(codeg<=1,"projective pair uniqueness");
   stats.incidencePairs++;
   if(!codeg){U++;if(pts[S[i]][1]!==pts[S[j]][1])across++;}
 }
 const z=d.map(v=>p+1-v), t=abs.length-p-1;
 check(sum(z.map(x=>x*x))+2*U===(2*p+1)*deficiency,"centered packing");
 check(across>=(r-abs.length)*t+sum(z.filter((v,i)=>pts[S[i]][1]===1)),"line deficit charge");
 if(t>0)check(deficiency>t,"more absolute points");
 const score=(D+abs.length)/2-r;
 check(score<=(p**3+p)/2,"subplane score");
 if(score===(p**3+p)/2){
   check(U===0&&abs.length===p+1&&d.every(x=>x===p+1),"equality is incidence-closed");
   stats.equalityRows++;
 }
 stats.subsetRows++;
}
for(const [q,modulus,p] of [[16,19,4],[32,37,4],[64,67,8]]){
 const ambient=field(q,modulus), {mul,pts}=ambient, universe=range(pts.length), r=p*p+p+1;
 const fixed=x=>{let y=x;for(let i=1;i<p;i++)y=mul(y,x);return y===x;};
 const standard=universe.filter(i=>pts[i].every(fixed));
 if(standard.length===r){
   examine(ambient,standard,p);stats.subplanes++;
   for(let trial=0;trial<90;trial++){
     const S=standard.slice(), x=rng(r), outsiders=universe.filter(v=>!S.includes(v));
     S[x]=outsiders[rng(outsiders.length)];
     examine(ambient,S,p);
   }
 }else check(standard.length===7,"subfield obstruction");
 const absolute=universe.filter(i=>pts[i][1]===0), ordinary=universe.filter(i=>pts[i][1]===1&&i!==0);
 for(let trial=0;trial<240;trial++){
   const a=trial%Math.min(r+1,absolute.length+1), s=new Set(trial%2&&a<r?[0]:[]);
   const candidates=absolute.slice();
   for(let i=0;i<a;i++){
     const j=rng(candidates.length);s.add(candidates[j]);candidates[j]=candidates.at(-1);candidates.pop();
   }
   const pool=ordinary.slice();
   while(s.size<r){const j=rng(pool.length);s.add(pool[j]);pool[j]=pool.at(-1);pool.pop();}
   examine(ambient,[...s],p);
 }
 if(q===16){
   const sub=range(q).filter(fixed), orbit=new Set();
   for(const a of range(q))for(const b of range(q))for(const c of range(q))for(const d of range(q)){
     if((mul(a,d)^mul(b,c))!==1)continue;
     const image=sub.flatMap(x=>sub.map(y=>q*(mul(a,x)^mul(b,y))+(mul(c,x)^mul(d,y))));
     orbit.add(image.sort((x,y)=>x-y).join(","));
   }
   check(orbit.size===q*(q*q-1)/(p*(p*p-1)),"classical orbit count");
   stats.basisOrbit=orbit.size;
 }
}
console.log(JSON.stringify(stats));
