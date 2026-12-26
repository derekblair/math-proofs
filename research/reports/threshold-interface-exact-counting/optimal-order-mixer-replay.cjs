// Exact replay for the optimal-order singular-value construction.
// All spectator pair updates computed literally, not by their claimed imbalance formula.
const fail=m=>{throw Error(m)}, assert=(p,m)=>{if(!p)fail(m)};
const u=(q,k)=>1-2*((q>>k)&1), r=(q,b)=>b?-u(q,0)*u(q,1)*u(q,2):u(q,0)*u(q,1);
const p=x=>{let z=0;while(x){z^=1;x&=x-1}return z};
const enc=s=>Array.from({length:24},(_,q)=>+(s*u(q,0)+u(q,1)+u(q,2)>0));
const full=Array(24).fill(1),empty=Array(24).fill(0),plus=enc(1),minus=enc(-1),same=(a,b)=>a.every((v,i)=>v===b[i]);
const raw=(v,pad)=>Array.from({length:24},(_,j)=>j===0?v:j<8?+pad:j<16?1:0);
const power=n=>{let z=1;while(z<n)z*=2;return z};
const proj=(a,k,b)=>{let v=0;for(let q=0;q<8;q++)v+=a[8*k+q]*r(q,b);return v};
const update=(old,delta,a)=>old.map((v,q)=>{const s=delta+a[0]*u(q,0)+a[1]*u(q,1)+a[2]*u(q,2);return s===0?v:+(s>0)});
const sum=a=>a.reduce((s,v)=>s+v,0);
let stats={circuits:0,restrictions:0,assignments:0,activeSteps:0,allPairUpdates:0,favorablePaths:0,blockProducts:0,orthogonalityChecks:0,localScores:0};
function compiler(n,gates,opt){
 const I=2*n,A=3*n,G=A+2,B=G+gates.length,R=power(Math.max(2*B+1,opt?B*B:0)),L=2*n+1,S=2*R*L,M=B+S;
 const ss=(z,t,j)=>p(z&j)^+(j<2*n&&j<t);
 function mode(i,j,k){
  if(j<I)return +(k===0&&i>=I&&i<A&&j!==i-I);
  if(k!==0)return j===A||j===A+1?2:0;
  if(i<I||i===A||i===A+1)return j===A?2:0;
  if(i<A)return 0;
  const g=gates[i-G];
  if(j===A&&g.b!==0)return g.b>0?2:3;
  const w=g.w.find(q=>q[0]===j);return w?(w[1]>0?2:3):0;
 }
 const modes=Array.from({length:B},(_,i)=>Array.from({length:3*B},(_,q)=>mode(i,Math.floor(q/3),q%3)));
 function firstSpect(x,t,delta){
  const z=[...x,...Array.from({length:n},(_,j)=>j<n-t?0:-1)];
  let inc=0;
  // Precompute the physical majority update for all possible scores: each pair
  // consists of a full and an empty block, with identical incoming active modes.
  const cases=new Map;
  for(let a=-2*n;a<=2*n;a++){
   const f=update(full,delta,[a,0,0]),e=update(empty,delta,[a,0,0]);
   for(const v of [f,e])for(let k=0;k<3;k++)for(let b=0;b<2;b++)assert(proj(v,k,b)===0,'spectator invisible');
   cases.set(a,sum(f)+sum(e)-24);
  }
  for(let h=0;h<R;h++){
   let a=0;for(let j=0;j<2*n;j++)a+=(ss(h,0,j)?-1:1)*z[j];
   let fav=false;
   for(let t1=0;t1<L;t1++){
    const c=cases.get(a);assert(delta===0?c===0:delta*c>=0,'no opposing pair');inc+=c;stats.allPairUpdates++;
    if(Math.abs(a)<=1){fav=true;if(delta!==0)assert(Math.abs(c)>=12,'favorable');}
    if(t1<2*n)a-=2*(ss(h,0,t1)?-1:1)*z[t1];
   }
   assert(fav,'sign path');stats.favorablePaths++;
  }
  assert(delta===0?inc===0:Math.abs(inc)>=12*R,'amplification');
  return inc;
 }
 function evaluate(x,t){
  const wt=sum(x),delta=wt-t;
  let a=[...x.map(v=>raw(v,false)),...Array.from({length:n},(_,j)=>raw(+(j<n-t),true)),...Array.from({length:n},()=>minus),plus,plus,...gates.map(()=>plus)];
  assert(sum(a.map(sum))-12*B===delta,'initial imbalance');
  const inc=firstSpect(x,t,delta);
  const next=(a,D)=>{
   const z=a.map(v=>Array.from({length:6},(_,q)=>proj(v,Math.floor(q/2),q%2)));
   return modes.map((row,i)=>{
    const b=[0,0,0];row.forEach((m,q)=>b[q%3]+=(m&1?-1:1)*z[Math.floor(q/3)][2*(q%3)+(m>>1)]);
    stats.localScores+=24;
    return update(a[i],D,b);
   })
  };
  a=next(a,delta);stats.activeSteps++;
  if(delta!==0){const D=inc+sum(a.map(sum))-12*B;assert(Math.abs(D)>12*B&&D*delta>0,'strict dominance');const b=next(a,D);assert(b.every(v=>v.every(y=>y===+(delta>0))),'active collapse');return +(delta>0);}
  for(let l=0;l<=gates.length;l++){
   assert(a.every(v=>same(v,plus)||same(v,minus)),'encoded');
   for(let i=0;i<n;i++)assert(same(a[I+i],x[i]?plus:minus),'memory');
   assert(sum(a.map(sum))===12*B,'balance');
   if(l<gates.length){a=next(a,0);stats.activeSteps++;}
  }
  const v=new Int8Array(B);x.forEach((b,j)=>v[I+j]=2*b-1);gates.forEach((g,j)=>v[G+j]=Math.sign(g.b+g.w.reduce((s,[i,w])=>s+w*v[i],0)));
  assert(a[B-1][2]===+(v[B-1]>0),'circuit');
  const b=next(a,0);assert(b.every((v,j)=>same(v,a[j])),'fixed');
  return a[B-1][2];
 }
 // Exact column Gram for path signs, using every starting row and every flip.
 if(opt) for(let j=0;j<B;j++)for(let k=0;k<B;k++){
  let s=0;for(let h=0;h<R;h++)for(let t=0;t<L;t++)s+=ss(h,t,j)===ss(h,t,k)?2:-2;
  assert(s===(j===k?S:0),'path Gram');stats.orthogonalityChecks++;
 }
 assert(R>2*B&&M===B+S,'size');
 return evaluate;
}
let z=32519;const rnd=n=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return(z>>>8)%n};
for(let n=1;n<=5;n++)for(let f=0;f<5;f++){
 const gates=[],I=2*n,G=3*n+2;
 for(let j=0;j<4;j++){
  const ids=Array.from({length:n+j},(_,k)=>k<n?I+k:G+k-n),a=ids[rnd(ids.length)],b=ids[rnd(ids.length)],k=rnd(5);
  gates.push(k===4?{w:[],b:rnd(2)?1:-1}:k===0||a===b?{w:[[a,-1]],b:0}:k===3?{w:[[a,1]],b:0}:{w:[[a,1],[b,1]],b:k===1?-1:1});
 }
 const ev=compiler(n,gates,f===0);stats.circuits++;
 for(let t=0;t<=n;t++){stats.restrictions++;for(let m=0;m<2**n;m++){ev(Array.from({length:n},(_,i)=>(m>>i)&1),t);stats.assignments++;}}
}
// Check local Walsh orthogonality directly for all 64 x 64 possible mode blocks;
// smaller inner product factors suffice because target rows factor by cube copy.
for(let a=0;a<64;a++)for(let b=0;b<64;b++){
 for(let k=0;k<3;k++)for(let l=0;l<3;l++){const mode=(a>>(2*k))&3;let v=0;for(let q=0;q<8;q++)v+=(mode&1?-1:1)*r(q,mode>>1)*u(q,l);assert(v===0,'local product');stats.blockProducts++;}
}
for(let s of [-1,1])for(let k=0;k<3;k++){assert(proj(enc(s),k,0)===0,'r0');assert(proj(enc(s),k,1)===2*s,'r1');}
console.log(JSON.stringify(stats));