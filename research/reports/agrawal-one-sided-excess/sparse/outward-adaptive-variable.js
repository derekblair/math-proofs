// Exact arithmetic model of the Lean 18-bit adaptive outward terminal checker.
// A replay result here is external, not an additional kernel proof.
function evaluator(Ngrid) {
const T=1n<<48n,S=1<<18,SB=BigInt(S),AD=1<<17,H=AD*S,G=H/1024,B=1024n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function log(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const p=[];for(let j=-60n;j< -8n;j+=2n)p.push([1n,1n<<(-j)]);
for(let j=-8n;j< -1n;j++)for(let i=0n;i<8n;i++)p.push([8n+i,8n*(1n<<(-j))]);
p.push([1n,2n]);
const logs=p.map(([P,D])=>[log(D,P),log(D,D-P)]);
const a=[];for(let j=-14;j<0;j++)for(let k=0;k<8;k++)a.push((8+k)*2**(j+14));a.push(AD);
const root=a.map(v=>Number(srt(4n*SB*SB*BigInt(v)/BigInt(AD))+1n));
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
const tabs=[[T]];for(let f=1;f<=16;f++){const pre=tabs[f-1],row=[];for(let j=0;j<Math.min(32769,2**f);j++){const h=pre[j>>1];const y=ce(h*h,T);row.push(j%2===0?y:ce(y*E,T));}tabs.push(row);}for(let j=0n;j<=32n*B;j++)ft.push(Number(ce(j*tabs[16][Number(j)]*SB,B*T)));
const peak=Number(ce(1000n*SB,2718n)),flat=ft[32768];
const powers=Array.from({length:1024},(_,i)=> {const k=BigInt(i);return k**k;});

const NN=BigInt(Ngrid),D=NN*NN,Q=64n,SS=1n<<18n,AS=1n<<17n,BS=1n<<35n,BU=1n<<25n;
const cache=new Map(), jc=new Map();
function shape(p,k){
 let key=Number(p*1024n+k);
 if(cache.has(key))return cache.get(key);
 const K=k*k;
 function lx(n,k){return k?log(n,k):[0n,0n]}
 let a,b,den;
 if(p===0n){
   const [L,U]=lx(D,K);
   a=(D-K)*T-K*U;b=(D-K)*T-K*L;den=D;
 } else {
   const n=Q*D,x=p*K,y=n-x;
   const A=log(Q,p),H=log(Q,Q-p),C=lx(n,x),F=lx(n,y);
   a=x*A[0]+y*H[0]-x*C[1]-y*F[1];
   b=x*A[1]+y*H[1]-x*C[0]-y*F[0];den=p*D;
 }
 if(b<0n)throw 'negative upper';
 const z=den*(1n<<30n),out=[a<=0n?0n:a/z,ce(b,z)];
 cache.set(key,out);return out;
}
function r18(U,V){return srt((SS*SS*U)/V)+1n}
function jac(p,k){let i=Number(p*1024n+k);if(!jc.has(i))jc.set(i,r18(Q*D,Q*D-p*k*k));return jc.get(i)}
const KP=BigInt(peak);
function tail(L){const m=L/BU;return L<BS?KP:BigInt(ft[Number(m<32768n?m:32768n)]);}
function band(L,U){
 const b=U<=BS?BigInt(ft[Number(ce(U,BU))]):KP;
 return L>=BS?tail(L):b;
}
function row(p0,p1,t0,t1,K){
 const l=t0*16384n,u=t1*16384n;
 let integr=0n;
 for(let j=0n;j<NN;j++)integr+=band(l*shape(p0,j+1n)[0],u*shape(p1,j)[1])*jac(p1,j+1n);
 const M=2n*r18(1n,512n),R=r18(100n*u,157n*AS),A=2n*r18(u,512n*AS);
 const V=(2n*jac(p1,NN)-SS)*KP;
 let error=M*V;
 if(K>0n){
   const d=ce(2n*SS*NN,512n*K),Y=tail(l*shape(p0,K)[0]);
   const E=M*((2n*jac(p1,K)-SS)*Y)+d*V;
   if(E<error)error=E;
 }
 const at=tail(l*shape(p0,0n)[0]);
 return R*(2n*SS*integr+NN*error)+A*at*NN*SS*SS;
}

return row;
}
const tree=[["t",246],["t",129],["t",70],["t",41],["t",26],["t",19],["t",15],["p",16],["l",256,32],["p",24],["l",192,32],["t",13],["l",128,32],["l",128,32],["p",16],["t",17],["p",8],["l",320,32],["l",128,64],["p",8],["t",18],["l",128,32],["l",96,32],["t",18],["l",128,32],["l",96,64],["t",17],["p",24],["l",128,64],["t",16],["l",128,32],["l",128,32],["p",24],["t",18],["l",128,64],["l",128,64],["t",18],["l",128,64],["l",128,64],["p",16],["t",22],["p",8],["t",20],["l",96,64],["t",21],["l",96,128],["l",96,128],["t",20],["l",96,64],["t",21],["l",96,128],["l",96,128],["t",24],["p",8],["t",23],["p",4],["l",96,64],["l",96,64],["p",4],["l",96,64],["l",96,64],["t",23],["l",96,128],["l",96,128],["p",8],["t",25],["p",4],["l",96,64],["l",96,64],["p",4],["l",96,64],["l",96,64],["t",25],["l",96,128],["l",96,128],["t",22],["p",24],["t",20],["l",128,64],["t",21],["l",128,128],["l",128,128],["t",20],["l",128,64],["t",21],["l",128,64],["l",128,64],["p",24],["t",24],["t",23],["l",128,128],["l",128,128],["t",25],["l",128,128],["l",128,64],["t",24],["p",28],["l",128,64],["l",128,64],["l",128,256],["t",33],["p",16],["t",29],["p",8],["t",27],["p",4],["l",96,64],["l",96,64],["t",28],["p",4],["l",96,64],["l",96,64],["l",96,256],["t",27],["l",96,128],["t",28],["l",96,128],["l",96,128],["p",8],["t",31],["t",30],["l",96,128],["l",96,128],["p",4],["l",96,128],["l",96,64],["t",31],["p",12],["l",96,64],["l",96,64],["l",96,128],["t",29],["p",24],["t",27],["l",128,64],["l",128,256],["p",28],["l",128,64],["l",128,64],["p",24],["t",31],["l",128,128],["l",128,64],["t",31],["l",128,64],["l",128,64],["p",16],["t",37],["p",8],["t",35],["l",96,256],["l",96,128],["t",35],["l",128,64],["l",128,64],["p",8],["t",39],["l",96,64],["l",128,64],["l",128,128],["t",37],["p",24],["l",128,256],["l",128,128],["p",24],["l",128,64],["l",128,64],["t",55],["p",16],["t",48],["t",44],["p",8],["l",128,64],["l",128,64],["p",8],["l",128,64],["l",128,64],["p",8],["l",128,128],["l",128,64],["t",48],["p",24],["l",128,128],["l",128,128],["p",24],["l",128,64],["l",192,64],["p",16],["t",62],["p",8],["l",128,64],["l",128,64],["l",128,256],["t",62],["p",24],["l",192,64],["l",192,64],["l",192,256],["t",99],["p",16],["t",84],["p",8],["l",192,64],["l",192,64],["l",192,256],["t",84],["p",24],["l",192,64],["l",192,64],["p",24],["l",192,64],["l",256,64],["p",16],["t",114],["l",192,128],["l",192,128],["p",24],["l",256,256],["l",256,256],["t",187],["p",16],["t",158],["p",8],["l",256,64],["l",256,64],["l",256,128],["t",158],["p",24],["l",256,64],["l",256,128],["p",24],["l",256,64],["l",320,64],["p",16],["t",216],["l",256,128],["l",256,128],["p",24],["l",320,256],["l",320,256],["t",363],["p",16],["t",304],["p",8],["l",320,64],["l",320,128],["l",320,256],["t",304],["p",24],["l",320,128],["l",320,128],["p",24],["l",320,128],["l",320,128],["p",16],["t",421],["l",320,128],["l",320,128],["p",24],["l",320,256],["l",384,512]];
const maps=new Map();
let i=0, leaves=0, originalCells=0, cells=0, hi=0n, hd=1n;
function visit(p0,p1,t0,t1) {
  const rec=tree[i++];
  if(!rec)throw Error('incomplete tree');
  const [tag,k,n]=rec;
  if(tag==='p'&&p0<k&&k<p1){visit(p0,k,t0,t1);visit(k,p1,t0,t1);return;}
  if(tag==='t'&&t0<k&&k<t1){visit(p0,p1,t0,k);visit(p0,p1,k,t1);return;}
  if(tag!=='l'||![32,64,128,256,512].includes(n)||!(0<k&&k<=512)||k*n%512)throw Error('invalid leaf');
  if(!maps.has(n))maps.set(n,evaluator(n));
  const z=maps.get(n)(BigInt(p0),BigInt(p1),BigInt(t0),BigInt(t1),BigInt(k*n/512));
  const den=BigInt(n)*(1n<<72n);
  if(1000n*z>=735n*den)throw Error('unsafe terminal numerator '+[p0,p1,t0,t1,n,k]);
  if(z*hd>hi*den){hi=z;hd=den;}
  leaves++;originalCells+=(p1-p0)*(t1-t0);cells+=n;
}
visit(0,32,12,480);
if(i!==tree.length||leaves!==131||originalCells!==14976||cells!==13760)throw Error('wrong cover totals');
console.log(JSON.stringify({leaves,originalCells,quadratureCells:cells,exactUpper:hi.toString()+'/'+hd.toString(),diagnostic:Number(hi)/Number(hd)}));
