function exactFit(max,S){
 const F=[1n],P=[1n],mem=new Map();
 for(let i=1;i<=max;i++){F.push(F[i-1]*BigInt(i));P.push(BigInt(i)**BigInt(i));}
 return (n,k)=>{if(k===0)return S;
 const key=n*(max+1)+k;if(mem.has(key))return mem.get(key);
 const z=S*(F[n]/(F[k]*F[n-k]))*P[k]*P[n-k],den=P[n],h=(z+den-1n)/den;
 mem.set(key,h);return h;};
}
const groupedGen=(mass,N,Q=256,depth=20,target=650)=>{
const T=1n<<48n,S=1n<<18n,AD=1n<<17n,ONE=1n<<35n,U=1n<<25n,bb=BigInt(mass),q=BigInt(Q),nn=BigInt(N),D=nn*nn;
const C=(a,b)=>-((-a-(a>=0n?b-1n:0n))/b);
const ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b;
const rt=x=>{if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}};
const root=(x,y)=>rt(S*S*x/y)+1n;
const L2=195103586505159n;
const anchor=[0n,62809325909297n,114128281861724n,157517840876031n];
const logMemo=new Map();
function log(P,Q){
 if(Q===0n)return[0n,0n];
 const key=P+':'+Q;let h=logMemo.get(key);if(h)return h;
 let e=0n;while(P>2n*Q){Q*=2n;e++;}
 const a=P-Q,d=P+Q;
 if(a<0n||3n*a>d)throw Error('bad normalization');
 let x=a,y=d,b=a*a,c=d*d,z=e*L2;
 for(let i=0n;i<16n;i++){z+=(2n*T*x)/((2n*i+1n)*y);x*=b;y*=c;}
 h=[z,z+17n*(e+1n)];logMemo.set(key,h);return h;
}
const E=ceil(T*(2n*1024n**2n-2n*1024n+1n),2n*1024n**2n);
const exp=[T],tab=[0n];
for(let j=1;j<=32768;j++){const y=ceil(exp[Math.floor(j/2)]**2n,T);exp.push(j%2?ceil(y*E,T):y);tab.push(ceil(BigInt(j)*exp[j]*S,1024n*T));}
const expLower=[T], yLower=[0n];
for(let j=1;j<=32768;j++){
let y=expLower[Math.floor(j/2)]**2n/T;if(j%2)y=y*1023n/1024n;
expLower.push(y);yLower.push(BigInt(j)*y*S/(1024n*T));}
function minBand(l,h){
 if(h>32768n*U)return 0n;
 const a=yLower[Number(l/U)],b=yLower[Number(ceil(h,U))];
 return a<b?a:b;
}
const peak=ceil(1000n*S,2718n);
function tail(x){if(x<ONE)return peak;const j=x/U;return tab[Number(j<32768n?j:32768n)];}
function band(l,h){return l>=ONE?tail(l):h<=ONE?tab[Number(ceil(h,U))]:peak;}

const maxN=depth,step=N,entire=[];
for(let n0=mass;n0<=maxN;n0+=step){
 logMemo.clear();
 const n1=Math.min(n0+step-1,maxN),scores=new Map(),rates=new Map(),fit=exactFit(n1,S);
 function rate(n,k,p){
  const id=n+":"+k+":"+p;if(rates.has(id))return rates.get(id);
  const A=BigInt(n),B=BigInt(k),P=BigInt(p),C=A-B;
  const u=log(q,P),v=log(q,q-P),x=log(A,B),y=log(A,C),d=2n**30n;
  const lo=B*(u[0]-x[1])+C*(v[0]-y[1]),hi=B*(u[1]-x[0])+C*(v[1]-y[0]);
  const z=[lo>0n?lo/d:0n,ceil(hi,d)];rates.set(id,z);return z;
 }
 function clip(b){
  const [n,N,p,P,a,A]=b,l=Math.max(p,Math.floor(Q/(2*N))),h=Math.min(P,Math.ceil(16*Q/n));
  if(l>h||4*A*h*N<=Number(AD)*Q)return null;
  return [n,N,l,h,a,A];
 }
 const base=S**4n;
 function E(b){
  const id=b.join();if(scores.has(id))return scores.get(id);
  const d=clip(b);if(!d)return 0n;
  const [n,N,p,P,lo,hi]=d,L=BigInt(lo),H=BigInt(hi);let sum=0n;
  for(let k=0;k<=Math.floor(N/2);k++)for(let side=0;side<2;side++){
   const m=Math.max(n,2*k+side);if(m>N)continue;
   const u=side?Q-P:p,v=side?Q-p:P;
   const zA=rate(m,k,u),zD=rate(N,k,v);
   const low=k*Q<m*u?zA[0]:k*Q>N*v?zD[0]:0n;
   const high=k*Q<=m*u?zD[1]:k*Q>=N*v?zA[1]:zA[1]>zD[1]?zA[1]:zD[1];
   sum+=S*fit(m,k)*band(L*low,H*high);
  }
  const z=2n*root(H,AD)*sum;scores.set(id,z);return z;
 }
 let leaves=0,skip=0,bad=0,nodes=0,worst=0n;const errors=[];
 function rec(b,d){
  nodes++;if(!clip(b)){skip++;return[0];}
  const y=E(b);
  if(100000n*y<=138620n*base){leaves++;if(y>worst)worst=y;return[1];}
  if(d===0||nodes>50000){bad++;if(errors.length<6)errors.push([b,Number(y)/Number(base)]);return null;}
  let best;
  for(const j of [0,2,4]){
   const m=Math.floor((b[j]+b[j+1])/2);
   if(j===0?b[j]>m||m>=b[j+1]:b[j]>=m||m>=b[j+1])continue;
   const l=b.slice(),r=b.slice();l[j+1]=m;r[j]=m+(j===0?1:0);
   const x=E(l),z=E(r),obj=3n*(x>z?x:z)+x+z;
   if(!best||obj<best.obj)best={l,r,j,m,obj};
  }
  if(!best){bad++;return null;}
  return [best.j,best.m,rec(best.l,d-1),rec(best.r,d-1)];
 }
 const b=[n0,n1,Q/64,Q/8,0,131072],tree=rec(b,30);
 entire.push({root:b,tree:bad?null:tree,leaves,skip,bad,nodes,worst:String(worst),errors});if(bad)break;
}
return {entire,scale:String(S**4n)};
};
function independentFit(max,S){
 const rows=new Map(),memory=new Map();const P=Array.from({length:max+1},(_,i)=>BigInt(i)**BigInt(i));
 return (n,k)=>{if(k===0)return S;
 const key=n*(max+1)+k;if(memory.has(key))return memory.get(key);
 let a=rows.get(n);if(!a){a=[0,1n];rows.set(n,a);}
 for(let i=a[0]+1;i<=k;i++)a[1]=a[1]*BigInt(n+1-i)/BigInt(i);
 for(let i=a[0];i>k;i--)a[1]=a[1]*BigInt(i)/BigInt(n+1-i);
 a[0]=k;
 const num=S*a[1]*P[k]*P[n-k],den=P[n];
 const q=num/den,r=num%den===0n?q:q+1n;memory.set(key,r);return r;};
}
const groupedAudit=(cfg)=>{
const {N,Q,mass,target}=cfg;const S=2n**18n,T=2n**48n,A=131072n,step=2n**25n,one=2n**35n,D=BigInt(N)**2n,M=BigInt(Q),B=BigInt(mass);
const up=(x,y)=> x>=0n?(x+y-1n)/y:x/y;
function sqrtCeilScaled(x,y){
  const a=S*S*x,q=a/y;if(q<2n)return q*q*y===a?q:q+1n;
  let h=2n**BigInt(Math.ceil(q.toString(2).length/2));while(1){const v=(h+q/h)/2n;if(v>=h)return h*h*y===a?h:h+1n;h=v;}
}
function reduce(a,b) {let x=a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x];}
function atanh(c,d) {
 // Downward fixed-point term rounding. Bound dropped ticks and remainder separately.
 if(!c)return [0n,0n];
 const z=c*c,w=d*d;
 let v=c,dv=d,s=0n;
 for(let k=1n;k<40n;k+=2n){s+=2n*T*v/(k*dv); v*=z;dv*=w;}
 // 20 truncation errors, and the geometric tail upper bound at c/d â¤ 1/3.
 return [s,s+20n+up(2n*T*v*w,41n*dv*(w-z))];
}
const ln2=atanh(1n,3n), logs=new Map();
function bracket(n,dnt) {
 if(!dnt)return [0n,0n];if(n===dnt)return[0n,0n];
 const key=n+","+dnt; if(logs.has(key))return logs.get(key);
 let d=dnt,k=0n;
 while(n>=2n*d){d*=2n;k++;}
 const [c,g]=reduce(n-d,n+d),[lo,hi]=atanh(c,g);
 const r=[lo+k*ln2[0],hi+k*ln2[1]];
 logs.set(key,r);return r;
}
let p=1024n;const ep=up(T*6n*p**3n,6n*p**3n+6n*p**2n+3n*p+1n), e=[T], fx=[0n];
for(let j=1;j<=32768;j++){const a=e[j>>1];const y=j%2?up(a*a*ep,T*T):up(a*a,T);e.push(y);fx.push(up(BigInt(j)*y*S,p*T));}
const em=(T*(6n*p**3n-6n*p**2n+3n*p-1n))/(6n*p**3n);
const expFloor=[T], lowFun=[0n];
for(let i=1;i<=32768;i++){
 const q=expFloor[i>>1];
 const val=i%2?q*q*em/(T*T):q*q/T;
 expFloor.push(val);lowFun.push(BigInt(i)*val*S/(p*T));
}
const low=(a,b)=>{
 const i=Number(a/step),j=Number(up(b,step));
 if(i<0||j>32768)return 0n;
 const f=lowFun[i],g=lowFun[j];return f<g?f:g;
};
const peak=up(1000n*S,2718n);
function tail(l){return l<one?peak:fx[Number(l/step>32768n?32768n:l/step)]}
function band(l,h){return h<=one?fx[Number(up(h,step))]:tail(l)}

const {root,tree}=cfg.group;
const [nl,nu]=root;
if(root.join()!==[nl,nu,Q/64,Q/8,0,131072].join())throw Error("root geometry");
const Z=S**4n,memo=new Map(),fit=independentFit(nu,S);let count=0,skips=0,fail=0,worst=0n,vol=0n;
const errors=[];
function rate(n,k,P){
 const key=n+":"+k+":"+P;if(memo.has(key))return memo.get(key);
 const N=BigInt(n),K=BigInt(k),C=N-K,p=BigInt(P),d=2n**30n;
 const [p0,p1]=bracket(M,p),[q0,q1]=bracket(M,M-p),[u0,u1]=bracket(N,K),[v0,v1]=bracket(N,C);
 const l=K*(p0-u1)+C*(q0-v1),h=K*(p1-u0)+C*(q1-v0);
 const y=[l>0n?l/d:0n,up(h,d)];memo.set(key,y);return y;
}
const todo=[[root,tree]];
while(todo.length){
 const [b,t]=todo.pop(),[n,N,pp,PP,a,H]=b;
 if(t.length===4){
 const [axis,x,lo,hi]=t,j=axis;
 if(![0,2,4].includes(j)||!Number.isInteger(x)||(j===0?x<b[j]||x>=b[j+1]:x<=b[j]||x>=b[j+1]))throw Error("invalid split: "+b);
 const l=b.slice(),h=b.slice();l[j+1]=x;h[j]=x+(j===0?1:0);todo.push([l,lo],[h,hi]);continue;}
 if(t.length!==1)throw Error("unknown leaf");
 vol+=BigInt(N-n+1)*BigInt(PP-pp)*BigInt(H-a);
 const lower=Number(M/(2n*BigInt(N))),upper=Number(up(16n*M,BigInt(n)));
 const p=pp>lower?pp:lower,P=PP<upper?PP:upper,empty=p>P||4n*BigInt(H)*BigInt(P)*BigInt(N)<=A*M;
 if(t[0]===0){if(!empty)throw Error("bad skip");skips++;continue;}
 if(t[0]!==1||empty)throw Error("bad arithmetic leaf");
 const aa=BigInt(a),hh=BigInt(H);
 let sum=0n;
 for(let k=0;k<=N/2;k++)for(let r=0;r<2;r++){
 const m=Math.max(n,2*k+r);if(m>N)continue;
 const L=r?Q-P:p,U=r?Q-p:P;
 const rows=[rate(m,k,L),rate(N,k,U)];
 const cut=k*Q<m*L?rows[0][0]:k*Q>N*U?rows[1][0]:0n;
 const ceilMax=k*Q<=m*L?rows[1][1]:k*Q>=N*U?rows[0][1]:rows.reduce((z,v)=>v[1]>z?v[1]:z,0n);
 sum+=S*fit(m,k)*band(aa*cut,hh*ceilMax);
 }
 const value=2n*sqrtCeilScaled(hh,A)*sum;
 if(value*100000n>138620n*Z){fail++;if(errors.length<6)errors.push([b,String(value)]);}
 if(value>worst)worst=value;count++;
}
const total=BigInt(nu-nl+1)*BigInt(Q/8-Q/64)*131072n;
if(vol!==total)throw Error("partition volume");
return {nl,nu,count,skips,fail,worst:String(worst),scale:String(Z),volume:String(vol),errors};
};

let groups=0,leaves=0,skips=0,next=4,max=0n,volume=0n;
for(const [low,step,high] of [[4,32,67],[68,64,259],[260,128,1024]])for(let l=low;l<=high;l+=step){
 const h=Math.min(high,l+step-1),q=groupedGen(l,step,2048,h,65053);
 const g=q.entire[0];if(g.bad||!g.tree||g.root[0]!==next||g.root[1]!==h)throw Error("generator failure "+JSON.stringify(g));
 const a=groupedAudit({N:2048,Q:2048,mass:16,target:65053,group:g});
 if(a.fail||a.nl!==l||a.nu!==h||a.count!==g.leaves||a.skips!==g.skip)throw Error("replay failure "+JSON.stringify(a));
 groups++;next=h+1;leaves+=a.count;skips+=a.skips;volume+=BigInt(a.volume);if(BigInt(a.worst)>max)max=BigInt(a.worst);
 console.log(JSON.stringify(a));
}
if(groups!==11||next!==1025||volume!==29976690688n)throw Error("full small coverage failed "+volume);
console.log("COMPLETE",JSON.stringify({groups,leaves,skips,next,volume:String(volume),max:String(max)}));
