// Exact directed outward continuum/table replay. See OUTWARD-ADAPTIVE-COMPACT.md.
const {rbox, adaptive, S} = (() => {
const S=1n<<40n,N=512n,N2=N*N,B=1024n;
function fl(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function ce(a,b){return -fl(-a,b)}
function logI(P,Q){if(P<Q||P>2n*Q)throw 'range';
 let A=P-Q,C=P+Q,an=A,cn=C,t=0n;
 for(let j=0n;j<16n;j++){t+=2n*S*an/((2n*j+1n)*cn);an*=A*A;cn*=C*C;}
 if(18n*S*an>=264n*cn)throw 'remainder';
 return [t,t+17n];
}
function sqrt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
const l2=logI(2n,1n),d=[],h=[];
for(let j=0n;j<=32n;j++){let dr=[],hr=[];for(let k=0n;k<=N;k++){
  let A=k*k,p0=0n,p1=0n;
  if(k){let v=k,s=0n;while(v<N){v*=2n;s++;}
    let [l,u]=logI(v,N);
    p0=fl(2n*A*(l-s*l2[1]),N2); p1=ce(2n*A*(u-s*l2[0]),N2);}
  if(j===0n){p0+=S*(N2-A)/N2;p1+=S*(N2-A)/N2;}
  else{let P=64n*N2-j*A,Q=(64n-j)*N2;let [l,u]=logI(P,Q);p0+=fl(P*l,j*N2);p1+=ce(P*u,j*N2);}
  dr.push([p0<0n?0n:p0,p1]);const P=64n*N2;hr.push(sqrt((S*S*P)/(P-j*A))+1n);
}d.push(dr);h.push(hr);}
const eS=ce(S*(2n*B*B-2n*B+1n),2n*B*B),F=[];let m=S;
for(let i=0n;i<=100000n;i++){F.push(ce(i*m,B));m=ce(m*eS,S);}
const peak=ce(1000n*S,2718n);
const Q=512n,cut=[32n,48n,64n,96n,128n,192n,256n,320n,384n];
function su(a,b){return sqrt(S*S*a/b)+1n}
function mul(a,b){return ce(a*b,S)}
function cap(v){return v>=S?F[Number(fl(v*B,S))]:peak}
const M=2n*su(1n,Q);

function rbox(j0,j1,l0,l1){
 let L=BigInt(l0),U=BigInt(l1),sum=0n;
 for(let k=0;k<Number(N);k++){
  let a=fl(L*d[j0][k+1][0],8n),b=ce(U*d[j1][k][1],8n);
  let f=a>=S?F[Number(fl(a*B,S))]:b<=S?F[Number(ce(b*B,S))]:peak;
  if(f===undefined)throw 'table range';
  sum+=ce(f*h[j1][k+1],S);
 }
 const root=su(25n*U,314n),v=mul(2n*h[j1][Number(N)]-S,peak);
 let mesh=mul(M,v),choice=0;
 for(const m of cut){
   const i=Number(m);
   const first=mul(M,mul(2n*h[j1][i]-S,cap(fl(L*d[j0][i][0],8n))));
   const rest=mul(ce(2n*S*N,Q*m),v);
   if(first+rest<mesh){mesh=first+rest;choice=i}
 }
 const atom=mul(2n*su(U,8n*Q),cap(fl(L*d[j0][0][0],8n)));
 return {total:ce(2n*root*sum,N*S)+mul(root,mesh)+atom,choice};
}
function adaptive(g=73n){
 const nodes=[];
 let max=0n,leaves=0,depth=0,calls=0;
 const test=(...a)=>{calls++;return rbox(...a)};
 const vmax=(a,b)=>a>b?a:b;
 function go(j0,j1,l0,l1,d,rec){
  const z=rec??test(j0,j1,l0,l1);
  if(100n*z.total<g*S){nodes.push(['l',z.choice]);leaves++;depth=Math.max(d,depth);max=vmax(max,z.total);return;}
  const jm=(j0+j1)>>1,lm=(l0+l1)>>1;
  const J=j1-j0>1?[test(j0,jm,l0,l1),test(jm,j1,l0,l1)]:null;
  const L=l1-l0>1?[test(j0,j1,l0,lm),test(j0,j1,lm,l1)]:null;
  if(!J&&!L)throw Error('unclosed '+[j0,j1,l0,l1,Number(z.total)/Number(S)]);
  if(J&&(!L||vmax(J[0].total,J[1].total)<vmax(L[0].total,L[1].total))){
    nodes.push(['p',jm]);go(j0,jm,l0,l1,d+1,J[0]);go(jm,j1,l0,l1,d+1,J[1]);
  }else{
    nodes.push(['t',lm]);go(j0,j1,l0,lm,d+1,L[0]);go(j0,j1,lm,l1,d+1,L[1]);
  }
 }
 go(0,32,12,480,0);
 return {nodes,leaves,depth,calls,max:Number(max)/Number(S)};
}
return {rbox, adaptive, S};
})();
const manifest = [["t",246],["t",129],["t",70],["t",41],["t",26],["t",19],["t",15],["p",16],["l",256],["p",24],["l",192],["t",13],["l",128],["l",128],["p",16],["t",17],["p",8],["l",320],["l",128],["p",8],["t",18],["l",128],["l",96],["t",18],["l",128],["l",96],["t",17],["p",24],["l",128],["t",16],["l",128],["l",128],["p",24],["t",18],["l",128],["l",128],["t",18],["l",128],["l",128],["p",16],["t",22],["p",8],["t",20],["l",96],["t",21],["l",96],["l",96],["t",20],["l",96],["t",21],["l",96],["l",96],["t",24],["p",8],["t",23],["p",4],["l",96],["l",96],["p",4],["l",96],["l",96],["t",23],["l",96],["l",96],["p",8],["t",25],["p",4],["l",96],["l",96],["p",4],["l",96],["l",96],["t",25],["l",96],["l",96],["t",22],["p",24],["t",20],["l",128],["t",21],["l",128],["l",128],["t",20],["l",128],["t",21],["l",128],["l",128],["p",24],["t",24],["t",23],["l",128],["l",128],["t",25],["l",128],["l",128],["t",24],["p",28],["l",128],["l",128],["l",128],["t",33],["p",16],["t",29],["p",8],["t",27],["p",4],["l",96],["l",96],["t",28],["p",4],["l",96],["l",96],["l",96],["t",27],["l",96],["t",28],["l",96],["l",96],["p",8],["t",31],["t",30],["l",96],["l",96],["p",4],["l",96],["l",96],["t",31],["p",12],["l",96],["l",96],["l",96],["t",29],["p",24],["t",27],["l",128],["l",128],["p",28],["l",128],["l",128],["p",24],["t",31],["l",128],["l",128],["t",31],["l",128],["l",128],["p",16],["t",37],["p",8],["t",35],["l",96],["l",96],["t",35],["l",128],["l",128],["p",8],["t",39],["l",96],["l",128],["l",128],["t",37],["p",24],["l",128],["l",128],["p",24],["l",128],["l",128],["t",55],["p",16],["t",48],["t",44],["p",8],["l",128],["l",128],["p",8],["l",128],["l",128],["p",8],["l",128],["l",128],["t",48],["p",24],["l",128],["l",128],["p",24],["l",128],["l",192],["p",16],["t",62],["p",8],["l",128],["l",128],["l",128],["t",62],["p",24],["l",192],["l",192],["l",192],["t",99],["p",16],["t",84],["p",8],["l",192],["l",192],["l",192],["t",84],["p",24],["l",192],["l",192],["p",24],["l",192],["l",256],["p",16],["t",114],["l",192],["l",192],["p",24],["l",256],["l",256],["t",187],["p",16],["t",158],["p",8],["l",256],["l",256],["l",256],["t",158],["p",24],["l",256],["l",256],["p",24],["l",256],["l",320],["p",16],["t",216],["l",256],["l",256],["p",24],["l",320],["l",320],["t",363],["p",16],["t",304],["p",8],["l",320],["l",320],["l",320],["t",304],["p",24],["l",320],["l",320],["p",24],["l",320],["l",320],["p",16],["t",421],["l",320],["l",320],["p",24],["l",320],["l",384]];
function replay(nodes) {
  let i=0, leaves=0, marked=0, max=0n;
  function cover(p0,p1,t0,t1) {
    const item=nodes[i++];
    if(!item||item.length!==2)throw Error('missing or invalid tree node');
    const [tag,x]=item;
    if(tag==='l') {
      const q=rbox(p0,p1,t0,t1);
      if(q.choice!==x||100n*q.total>=73n*S)throw Error('failed leaf '+[p0,p1,t0,t1]);
      leaves++;marked+=(p1-p0)*(t1-t0);if(q.total>max)max=q.total;
    } else if(tag==='p'&&Number.isInteger(x)&&p0<x&&x<p1) {
      cover(p0,x,t0,t1);cover(x,p1,t0,t1);
    } else if(tag==='t'&&Number.isInteger(x)&&t0<x&&x<t1) {
      cover(p0,p1,t0,x);cover(p0,p1,x,t1);
    } else throw Error('noninterior split');
  }
  cover(0,32,12,480);
  if(i!==nodes.length||marked!==14976||leaves!==131)throw Error('incorrect cover totals');
  return {leaves,originalCells:marked,exactUpper:max.toString()+'/'+S.toString(),maxDiagnostic:Number(max)/Number(S)};
}
if(typeof process!=='undefined'&&process.argv.includes('--generate'))console.log(JSON.stringify(adaptive().nodes));
else console.log(JSON.stringify(replay(manifest)));
