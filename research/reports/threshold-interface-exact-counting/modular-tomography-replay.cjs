'use strict';
// Reproducible arithmetic and interface checks; not the full certified CAPP implementation.
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}

const gs=a=>a.reduce(gcd,0);
function normals(d,T){const out=[];const f=(a,t)=>{if(a.length===d){if(gs(a)===1&&a.find(x=>x)>0)out.push(a);return;}for(let x=-t;x<=t;x++)f([...a,x],t-Math.abs(x));};f([],T);return out;}

function cross(a,b){return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];}

function directions3(T){
 const a=normals(3,T), V=new Map();
 for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
  let w=cross(a[i],a[j]),g=gs(w);if(!g)continue;let sign=Math.sign(w.find(x=>x));w=w.map(x=>x*sign/g);
  if(!w[0])continue;const key=w.join(",");if(!V.has(key))V.set(key,{v:w,A:[a[i],a[j]]});
 }
 return V;
}

function sieve(P){const a=new Uint8Array(P+1);const ps=[];for(let p=2;p<=P;p++)if(!a[p]){ps.push(p);for(let i=p*p;i<=P;i+=p)a[i]=1;}return ps;}

function bound2(D,R){let S=0;for(let l=1;l<=R;l++)for(let v=0;v<=l;v++)if(gcd(v,l)===1)S+=(v>0&&v<l?2:1)*v;return Math.min(S,Math.floor((D-1)/R)+1);}

function calc(){
 const rows=[];const m=new Map();
 for(let p of [509,1021,2039,4093,8191,16381,32749,65521,131071,262139]){
  const pp=sieve(p).filter(q=>q>p/2), D=1+pp.reduce((s,q)=>s+q-1,0);
  let xy=0,Rmax=0;for(let R=1;R<=256;R++){const a=bound2(D,R);if(a>xy){xy=a;Rmax=R;}}
  let z=0,tmax=0,sum=0;for(let T=1;T<=12;T++){
   if(!m.has(T))m.set(T,[...directions3(T).values()].reduce((a,b)=>a+b.v[0],0));
   const ZZ=Math.min(m.get(T),Math.floor((xy-1)/T)+1);if(ZZ>z){z=ZZ;tmax=T;sum=m.get(T);}
  }
  rows.push({P:p,primeCount:pp.length,D,L2:xy,Rmax,L3:z,T:tmax,sum});
 }
 return rows;
}

const results=calc();
const target=results.find(z=>z.P===16381);
if(target.D!==10683319||target.L2!==125687||target.L3!==17956||target.sum!==71161)throw Error("direction certificate changed");
// Trial division is independent of the sieve used above.
const testPrime=(x)=>{if(x<2)return false;for(let j=2;j*j<=x;j++)if(x%j===0)return false;return true};
const ps=Array.from({length:8191},(_,i)=>8191+i).filter(testPrime);
if(ps.length!==873||1+ps.reduce((s,p)=>s+p-1,0)!==target.D)throw Error("prime list mismatch");
console.log(JSON.stringify({directionCertificates:results}));
function tomographyRank(d,L,ps){
 const Q=65521, pmax=Math.max(...ps),list=ps.filter(p=>p!==pmax), D=L**d;
 if(L<=pmax)return {d,L,ps,rank:D,cols:0,rows:0};
 const rows=[],off=[];
 for(const p of list){off.push(rows.length);for(let i=0;i<p**d;i++)rows.push([]);}
 const coord=(a,n)=>{const z=[];for(let i=0;i<d;i++){z.push(a%n);a=Math.floor(a/n)}return z;};
 const proj=(a,p)=>a.reduceRight((s,x)=>s*p+x%p,0);
 let idx=0;
 for(let m=0;m<D;m++){
  const x=coord(m,L),y=x.map(n=>n%pmax);if(x.every((v,i)=>v===y[i]))continue;
  for(let i=0;i<list.length;i++){const a=off[i]+proj(x,list[i]), b=off[i]+proj(y,list[i]);if(a!==b){rows[a].push(idx+1);rows[b].push(-idx-1);}}
  idx++;
 }
 const piv=Array(idx), pivIx=[], inv=new Uint16Array(Q);inv[1]=1;for(let j=2;j<Q;j++)inv[j]=(Q-(Math.floor(Q/j)*inv[Q%j])%Q)%Q;
 for(const c of rows){if(!c.length)continue;const r=new Uint16Array(idx);for(const x of c)r[Math.abs(x)-1]=x>0?1:Q-1;
  for(let i=0;i<idx;i++){const s=r[i];if(!s)continue;const pr=piv[i];if(pr){
    for(let j=i+1;j<idx;j++){const x=(s*pr[j])%Q;r[j]=r[j]>=x?r[j]-x:r[j]+Q-x;}r[i]=0;
  }else{const h=inv[s];for(let j=i;j<idx;j++)r[j]=(h*r[j])%Q;piv[i]=r;pivIx.push(i);break;}}
  if(pivIx.length===idx)break;
 }
 return {d,L,ps,rank:pmax**d+pivIx.length,dimension:D,cols:idx,rows:rows.length};
}
const rankFixtures=[[1,11,[2,3,5,7]],[2,9,[2,3,5,7]],[2,10,[2,3,5,7]],[2,12,[2,3,5,7,11]],[2,15,[2,3,5,7,11]],[3,8,[2,3,5,7]],[3,9,[2,3,5,7]],[3,12,[2,3,5,7,11]],[3,13,[2,3,5,7,11]],[4,6,[2,3,5]],[4,8,[2,3,5,7]]];
console.log(JSON.stringify({ranks:rankFixtures.map(a=>tomographyRank(...a))}));
function replayVectorInterfaces(){
 const F=101,mod=(n,p=F)=>((n%p)+p)%p, pow=(x,e,p)=>{let y=1;for(;e;e>>=1,x=x*x%p)if(e&1)y=y*x%p;return y;},omega=pow(2,20,F);if(omega===1||pow(omega,5,F)!==1)throw Error("not fifth root");
 let seed=432131;function rand(a){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%a;}
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),range=(d,L)=>Array.from({length:L**d},(_,i)=>{const a=[];for(let j=0;j<d;j++)a.push(i%L),i=Math.floor(i/L);return a;});
 const key=a=>a.join(","), tab=(arr,f)=>{
  const M=new Map();for(const [z,c] of arr){const k=key(f(z));M.set(k,(M.get(k)??0)+c);}return M;
 };
 let vectorPotentials=0,frequencyTerms=0,walks=0,projectChecks=0,unwrappedChecks=0,sparseChecks=0;
 for(let d=1;d<=4;d++){
  const freq=range(d,5);
  for(let rep=0;rep<10;rep++){
   const n=3+rand(2),A=Array.from({length:n},()=>Array.from({length:n},()=>({v:Array.from({length:d},()=>rand(3)-1),w:rand(11)-5})));
   let want=0;
   for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let u=0;u<n;u++)for(let v=0;v<n;v++){
    const C=[A[a][u],A[b][u],A[b][v],A[a][v]];
    const y=Array.from({length:d},(_,i)=>C[0].v[i]-C[1].v[i]+C[2].v[i]-C[3].v[i]);
    if(y.every(x=>x===0))want+=C.reduce((z,k)=>z*k.w,1);
    walks++;
   }
   let got=0;
   for(const k of freq){
    let x=0;const V=A.map(l=>l.map(({v,w})=>{const e=mod(dot(v,k),5);return [mod(w*pow(omega,e,F)),mod(w*pow(omega,(5-e)%5,F))];}));
    const B=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>V[i].reduce((s,v,k)=>mod(s+v[0]*V[j][k][1]),0)));
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)x=mod(x+B[i][j]*B[j][i]);
    got=mod(got+x);frequencyTerms++;
   }
   if(got!==mod(want*freq.length))throw Error("vector potential mismatch");vectorPotentials++;
   if(d>1){const AA=Array.from({length:d-1},()=>Array.from({length:d},()=>rand(11)-5));
    const z=range(d,4).map(p=>[p.map(c=>c-5),rand(151)-75]), shift=Array.from({length:d-1},()=>rand(15)-7);
    const proj=x=>AA.map((u,i)=>dot(x,u)+shift[i]);
    for(const p of [2,3,5,7,11,13]){
     const direct=tab(z,x=>proj(x).map(y=>mod(y,p)));
     const first=tab(z,x=>x.map(y=>mod(y,p)));
     const via=tab([...first].map(([k,w])=>[k.split(",").map(Number),w]),x=>proj(x).map(y=>mod(y,p)));
     if(direct.size!==via.size||[...direct].some(([k,c])=>via.get(k)!==c))throw Error("pushforward failed");projectChecks++;
    }
   }
   // Concurrent lifted indicator products are checked for signed weights and mixed residues.
   for(const p of [3,5,7,11]){
    const pk=p**3,lab=Array.from({length:d},()=>rand(p));
    for(let k=0;k<100;k++){
     const z=Array.from({length:d},()=>rand(125)-63);
     const flag=z.every((v,i)=>mod(v,p)===lab[i]);
     let t=1;for(let i=0;i<d;i++)t=mod(t*(1-pow(mod(z[i]-lab[i],pk),p-1,pk)),pk);
     // cubic Newton step doubles p-adic precision; two iterations from mod p suffice here.
     for(let j=0;j<2;j++)t=mod(t*t*(3-2*t),pk);
     if(t!==+flag)throw Error("lifted product failed");unwrappedChecks++;
    }
   }
  }
 }
 // Enumerate all X-ray push-forwards on small cross-product fibers and compare coset test.
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};
 const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 for(let i=0;i<160;i++){
  const a=Array.from({length:3},()=>rand(11)-5),b=Array.from({length:3},()=>rand(11)-5);let v=cross(a,b);const g=v.reduce(gcd,0);if(!g)continue;v=v.map(x=>x/g);
  for(const x of range(3,7).map(z=>z.map(v=>v-3))){
   const exact=dot(a,x)===0&&dot(b,x)===0, relation=cross(v,x).every(a=>a===0);
   if(exact!==relation)throw Error("primitive projection fiber failed");sparseChecks++;
  }
 }
 return {vectorPotentials,frequencyTerms,walks,projectChecks,unwrappedChecks,sparseChecks};
}
const vector=replayVectorInterfaces();
if(vector.vectorPotentials!==40||vector.unwrappedChecks!==16000||vector.sparseChecks!==54537)throw Error('interface fixture count changed');
console.log(JSON.stringify({vector}));
