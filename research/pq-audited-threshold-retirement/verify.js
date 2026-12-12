"use strict";
// Run: node verify.js. Exact public synthetic route arithmetic only.
const H=1<<12,U=H-1,r=31,pop=new Uint8Array(H);
for(let i=1;i<H;i++)pop[i]=1+pop[i&(i-1)];
const supports=[];
for(let i=U;i&&supports.length<512;--i)if(pop[i]===6)supports.push(i);
function count(mask){
  const d=pop[mask],n=1<<d,full=n-1;
  const bits=[];for(let t=mask;t;t&=t-1)bits.push(t&-t);
  const join=new Uint16Array(n);
  for(const raw of supports){
    let p=0;for(let j=0;j<d;j++)if(raw&bits[j])p|=1<<j;join[p]=p;
  }
  for(let b=1;b<n;b*=2)for(let z=b;z<n;z++)if(z&b)join[z]|=join[z^b];
  const L=[];for(let z=0;z<n;z++)if(join[z]===z)L.push(z);
  const up=Array.from({length:n},()=>[]),dn=Array.from({length:n},()=>[]);
  const arcs=[];let intoDead=0;
  for(let i=0;i<L.length;i++)for(let j=i;j<L.length;j++){
    const x=L[i],y=L[j];if((x&y)!==x)continue;
    up[x].push(y);dn[y].push(x);if(x===y)continue;
    const diff=x^y;
    let t=(diff-1)&diff;while(t&&join[x|t]!== (x|t))t=(t-1)&diff;
    if(!t){arcs.push([x,y]);if(y===full)intoDead++;}
  }
  const A=[new Float64Array(n).fill(1)],B=[new Float64Array(n).fill(1)];
  for(let j=1;j<=r;j++){
    const a=new Float64Array(n),b=new Float64Array(n);
    for(const x of L){
      for(const y of up[x])a[x]+=A[j-1][y];
      for(const y of dn[x])b[x]+=B[j-1][y];
    }
    A.push(a);B.push(b);
  }
  let e=0;for(const [x,y] of arcs)for(let j=0;j<r;j++)e+=A[j][y]*B[r-j-1][x];
  const v=A[r][0]-1;e-=intoDead;
  assert(Number.isSafeInteger(v)&&Number.isSafeInteger(e));
  return e-v+1;
}
function assert(ok){if(!ok)throw new Error("exact check failed");}
const c=[0];for(let m=1;m<H;m++)c.push(count(m));
assert(c[U]===13829212797798);
let minExcess=Infinity;
for(let b=1;b<H;b++){
  const d=c[b]-960*(pop[b]-1);
  assert(d>=0 && (pop[b]!==2 || d===0));
  if(pop[b]>=3)minExcess=Math.min(minExcess,d);
}
assert(minExcess===19375);
for(let a=1;a<H;a++)for(let b=a;b;b=(b-1)&a)assert(c[b]<=c[a]);
const C=Array.from({length:13},()=>new Float64Array(H).fill(Infinity));
let partitions=0;
function partition(remaining,score,j,support){
  if(!remaining){partitions++;if(score<C[j][support])C[j][support]=score;return;}
  const b=remaining&-remaining,S=remaining^b;
  for(let x=S;;x=(x-1)&S){partition(S^x,score+c[x|b],j+1,support);if(!x)break;}
}
for(let m=0;m<H;m++)partition(m,0,0,m);
assert(partitions===27644437);
for(let k=1;k<=12;k++)for(let m=0;m<H;m++) C[k][m]=Math.min(C[k][m],C[k-1][m]);

const expected=[48593779028386,6815881572,28030534,1181288,165210,40320,31680,23040,14400,5760,0,0];
const best=new Float64Array(13).fill(Infinity);
const Omits=new Uint16Array(9);
let placements=0;
function enumerate(i,used) {
  if(i===12) {
    placements++;
    for(let k=1;k<=12;k++) {
      const R=C[k];let z=0;
      for(const b of Omits)z+=R[U^b];
      if(z<best[k])best[k]=z;
    }
    return;
  }
  const b=1<<i;
  for(let j=0;j<Math.min(9,used+1);j++){
    Omits[j]|=b;enumerate(i+1,Math.max(used,j+1));Omits[j]^=b;
  }
}
enumerate(0,0);
assert(placements===4211825&&expected.every((w,i)=>w===best[i+1]));
for(let k=6;k<=12;k++)assert(best[k]===960*Math.max(0,96-9*k));
assert(6*C[5][U]===519828); // Full placement in the passive comparison.
assert(best[5]*32===5286720&&9*C[5][U]*32===24951744);
let safetyCases=0,availabilityCases=0,paramCases=0;
for(let m=1;m<=9;m++){
  const T=(1<<m)-1;
  const avail=Array.from({length:m+1},()=>new Uint8Array(m+1).fill(m));
  for(let X=0;X<=T;X++)for(let Y=0;Y<=T;Y++){
    const a=pop[X],b=pop[Y],z=m-pop[X|Y];if(z<avail[a][b])avail[a][b]=z;
    availabilityCases++;
  }
  for(let a=0;a<=m;a++)for(let b=0;b<=m;b++)assert(avail[a][b]===Math.max(0,m-a-b));
  const safety=[];
  for(let q=0;q<=m;q++){
    const Q=(1<<q)-1;
    const W=Array.from({length:m+1},()=>new Uint8Array(m+1));
    for(let B=Q;;B=(B-1)&Q){
      const honest=Q^B,d=pop[B];
      for(let A=0;A<=T;A++){
        const a=pop[A],left=pop[(T^honest)|A];if(left>W[a][d])W[a][d]=left;
        safetyCases++;
      }
      if(!B)break;
    }
    for(let a=0;a<=m;a++)for(let b=0;b<=m;b++){
      if(a)W[a][b]=Math.max(W[a][b],W[a-1][b]);
      if(b)W[a][b]=Math.max(W[a][b],W[a][b-1]);
      assert(W[a][b]===m-Math.max(0,q-a-b));
    }
    safety.push(W);
  }
  for(let a=0;a<=m;a++)for(let b=0;b<=m;b++)for(let e=0;e<=m;e++){
    let possible=false;
    for(let q=1;q<=m;q++)for(let t=1;t<=m;t++){
      if(q<=avail[e][b]&&t<=avail[e][b]&&safety[q][a][b]<t)possible=true;
    }
    assert(possible===(m>=a+3*b+2*e+1));paramCases++;
  }
}
assert(safetyCases===698026&&availabilityCases===349524&&paramCases===3024);
const mod=x=>(x%11+11)%11;
function row(x,t){const R=[1];for(let j=1;j<t;j++)R.push(mod(R[j-1]*x));return R;}
function rank(rows,t){
  const R=rows.map(r=>[...r]);let n=0;
  for(let j=0;j<t;j++){
    const i=R.findIndex((r,k)=>k>=n&&r[j]!==0);if(i<0)continue;
    [R[n],R[i]]=[R[i],R[n]];
    const inv=[1,2,3,4,5,6,7,8,9,10].find(k=>mod(k*R[n][j])===1);
    R[n]=R[n].map(v=>mod(v*inv));
    for(let k=n+1;k<R.length;k++){
      const z=R[k][j];R[k]=R[k].map((v,i)=>mod(v-z*R[n][i]));
    }
    n++;
  }
  return n;
}
let thresholdSubsets=0;
for(const [m,t] of [[5,4],[8,6],[9,6],[9,7]]){
  for(let mask=0;mask<(1<<m);mask++){
    const R=[];for(let i=0;i<m;i++)if(mask>>i&1)R.push(row(i+1,t));
    const r=rank(R,t),withTarget=rank(R.concat([row(0,t)]),t);
    assert(r===Math.min(t,R.length));
    assert(withTarget===r+Number(R.length<t));
    thresholdSubsets++;
  }
}
assert(thresholdSubsets===1312);

let namedFaultControls=0,rand=19439003;
function draw(n){rand^=rand<<13;rand^=rand>>>17;rand^=rand<<5;return (rand>>>0)%n;}
for(let m=2;m<=6;m++){
  const T=(1<<m)-1;
  for(let x=0;x<100;x++){
    const P=Array.from({length:7},()=>draw(T+1)),R=Array.from({length:7},()=>draw(T+1));
    let maxP=0,maxUnion=0;
    for(const a of P){
      maxP=Math.max(maxP,pop[a]);for(const b of R)maxUnion=Math.max(maxUnion,pop[a|b]);
    }
    for(let t=1;t<=m;t++){
      const live=P.every(a=>pop[T^a]>=t);
      const cert=P.every(a=>{
        const left=T^a;
        for(let q=left;;q=(q-1)&left){
          if(R.every(b=>pop[q&~b]>=m-t+1))return true;
          if(!q)return false;
        }
      });
      assert((live&&cert)===(t>maxUnion&&t<=m-maxP));
      namedFaultControls++;
    }
  }
}
assert(namedFaultControls===2000);

console.log(JSON.stringify({namedFaultControls,partitions, placements, safetyCases,availabilityCases,paramCases,thresholdSubsets,
  routingWords:expected,routingBytes:expected.map(x=>32*x),
  fullPlacementBytes:C.slice(1).map(y=>288*y[U])}, null, 2));
