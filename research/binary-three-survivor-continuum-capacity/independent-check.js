
"use strict";
const F=1n<<44n, terms=16;
function logln(x,d) {
 if(x<d||x>2n*d)throw Error("bad norm");
 const t=(x-d)*F/(x+d), r=t*t/F;
 let power=t, s=0n;
 for(let k=0;k<terms;k++){s+=power/BigInt(2*k+1);power=power*r/F;}
 return 2n*s;
}
const ln2=logln(2n,1n);
function log2upper(x,d) {
 let e=0n;
 while(x<d){x*=2n;e--;}
 while(x>=2n*d){d*=2n;e++;}
 return e*F+((logln(x,d)+200n)*F+ln2-1n)/ln2;
}
function log2lo(x,d) {
 let e=0n;
 while(x<d){x*=2n;e--;}
 while(x>=2n*d){d*=2n;e++;}
 return e*F+logln(x,d)*F/(ln2+200n);
}
const Rtop=4n*F-log2lo(3n,1n);
const Ltop=(27n*log2upper(3n,1n)+1n)/2n-17n*F;
if(Ltop>=(9n*F)/2n||Ltop<=2n*F||Rtop+Ltop>=7n*F||2n*Rtop+Ltop>=10n*F)throw Error("constant cuts");
function direct(v,right) {
 const [a,b,c,d]=v,W=Array(8).fill(0),f=[1,1,2,6];
 for(let l=0;l<=3;l++)for(let m=0;m<=3-l;m++){
  const r=3-l-m, coeff=6/(f[l]*f[m]*f[r]), ends=coeff*a**l*d**r;
  for(let w=0;w<2**m;w++){
   let ones=0;
   for(let j=0;j<m;j++)ones+=(w>>j)&1;
   const output=(w<<r)+(right?2**r-1:0);
   W[output]+=ends*b**(m-ones)*c**ones;
  }
 }
 return W;
}
function run(maxD,limit,right) {
 const stats=Array.from({length:maxD+1},()=>[0,0,0,0,0,0,0]);
 const memo=new Map();let count=0, boxes=0, stops=[];
 const depthDen=2**maxD;
 const stack=[[0,0,0,0]];
 while(stack.length){
 const [a,b,c,d]=stack.pop();boxes++;
 if(boxes>limit){stops.push(["LIMIT",stack.length]);break;}
 // column d's stats: valid visited, q-patch, monotonic, two-switch1, two-switch0, certified, unresolved.
 stats[d][0]++;
 const M=2**d; const M3=M**3; const mbig=BigInt(M3); const unit=depthDen/M;
 const vs=[];
 for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++){
  let p=a+u,q=b+v,r=c+w;
  if(p<=q&&q<=r)vs.push([p,q,r]);
 }
 if(vs.length===0)throw Error("wrong numerical coverage partition");
 let minQ=M,maxQ=0;
 for(const [x,y,z] of vs){let q=right?M-y:z-y;minQ=Math.min(minQ,q);maxQ=Math.max(maxQ,q);}
 if(maxQ*96<=M||(M-minQ)*96<=M){stats[d][1]++;continue;}
 const low=[a,Math.max(0,b-a-1),Math.max(0,c-b-1),M-c-1],hi=[a+1,b-a+1,c-b+1,M-c];
 const pairH=[hi[1]*hi[2]+2*hi[0]*hi[2]+(right?2*(hi[0]+hi[1])*hi[3]:0),hi[1]*hi[2]+(right?0:2*hi[2]*hi[3])];
 const minProd=Math.min(minQ*(M-minQ),maxQ*(M-maxQ));
 const maxProd=minQ<=M/2&&M/2<=maxQ?M*M/4:Math.max(minQ*(M-minQ),maxQ*(M-maxQ));
 if(64*Math.min(...pairH)<=2*minProd&&minProd>0){stats[d][2]++;continue;}
 const Alo=2*low[0]*low[2]+low[1]*low[2]+(right?2*(low[0]+low[1])*low[3]:0);
 if(4*Alo>=3*maxProd&&4*pairH[0]<=5*minProd&&minProd>0){
  const l=direct(low,right), h=direct(hi,right);
  const minA=3*minQ*(M-maxQ)**2,maxA=3*maxQ*(M-minQ)**2;
  const minB=3*minQ**2*(M-maxQ),maxB=3*maxQ**2*(M-minQ);
  if(4*l[2]>=maxA&&80*h[5]<=minB){stats[d][3]++;continue;}
  if(4*l[5]>=maxB&&80*h[2]<=minA){stats[d][4]++;continue;}
 }
 if(d>=4){
  let valid=true;
  for(const [x,y,z] of vs){
   const key=(((x*unit)*(depthDen+1)+y*unit)*(depthDen+1)+z*unit);
   let Phi=memo.get(key);
   if(Phi===undefined){
    const row=direct([x,y-x,z-y,M-z],right), mp=row[2]+row[5], mixed=mbig-BigInt(row[0]+row[7]);
    let h=0n;
    for(const p of row)if(p)h-=BigInt(p)*log2upper(BigInt(p),mbig);
    const num=h-Rtop*mixed-Ltop*BigInt(mp);
    // all p denominator M^3 (dyadic), so scale once to fixed common depth.
    Phi=num*(BigInt(unit)**3n);
    memo.set(key,Phi);count++;
   }
   const scaled=Phi*BigInt(M*M);
   if(scaled<F*BigInt(depthDen)**3n*BigInt(16*(2*d+8))){valid=false;break;}
  }
  if(valid){stats[d][5]++;continue;}
 }
 if(d===maxD){stats[d][6]++;if(stops.length<60)stops.push([a,b,c,d]);continue;}
 for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++){
  const x=2*a+i,y=2*b+j,z=2*c+k;
  if(x<=y&&y<=z)stack.push([x,y,z,d+1]);
 }
 }
 return {right,boxes,count,stats,stops,Rtop:String(Rtop),Ltop:String(Ltop)};
}

const result=[run(9,350000,0),run(9,350000,1)];
for(let i=0;i<2;i++){
 const r=result[i],target=[[229167,255492,9],[60877,57954,8]][i];
 if(r.stops.length!==0||r.boxes!==target[0]||r.count!==target[1]||r.stats.findLastIndex(a=>a[0]>0)!==target[2])throw Error("coverage or replay mismatch");
}
console.log(JSON.stringify(result));
