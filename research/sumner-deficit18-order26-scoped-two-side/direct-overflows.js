
"use strict";
const assert=require("node:assert/strict");
const modes=[];
const a=8,H=49;
const ov=[];
for(let b=1;b<16;b++)for(let i=1;b+i<=16;i++){
 const u=b<3?b:2*b-2;
 const d=u-b+Math.ceil(i/2);
 if(d>a)ov.push({b,i,d,t:16-b-i,U:u});
}
for(const w of ov){
 const loc=['p+','v-','v+'];
 for(let j=1;j<w.i;j++)loc.push("x"+j+"+","x"+j+"-");
 const options=[];
 for(const where of loc)for(let z=1;z<=w.t;z++)options.push({where,z});
 function rec(t,lo,arr){
  if(!t){
   let r=1,vIn=0,tIn=0,vOut=0,tOut=0,inside=0;
   for(const {where,z} of arr){
    const cap=z>=2?2*z-2:z;
    if(where==='p+')r+=cap;
    else if(where==='v-'){vIn+=cap;tIn+=z;}
    else if(where==='v+'){vOut+=cap;tOut+=z;}
    else inside+=z;
   }
   let ii=w.i;if(w.b===14&&ii===1&&vIn===1){ii=2;vIn=0;tIn=0;}
   let no=ii-1+inside;
   let o0=inside?(inside===1?Math.min(ii+1,2*no-2):no===6&&ii===5&&inside===2?8:2*no-2):ii-1;
   const internal=arr.filter(a=>a.where.startsWith('x'));
   if(internal.length){
     const signs=[0,0];
     for(const c of internal)signs[Number(c.where.endsWith('-'))]+=Math.max(c.z,2*c.z-2);
     o0=Math.min(o0,ii-1+2*(signs[0]+signs[1]+Math.min(...signs)));
   }
   const C=w.U+ii+vIn+inside;
   modes.push({...w,ii,r,vIn,tIn,vOut,tOut,inside,o0,C,arr:[...arr]});return;
  }
  for(let j=lo;j<options.length;j++)if(options[j].z<=t){
   arr.push(options[j]);rec(t-options[j].z,j,arr);arr.pop();
  }
 }
 rec(w.t,0,[]);
}
function allocation(w,m,x,q,o,s){
 for(let u=0;u<=Math.min(a,q);u++)for(let z=0;z<=Math.min(w.r,x-q);z++)
  if(u+z+s<=x&&a-u<=m-1-o&&w.o0+w.r-z<=o&&w.C+a-u+w.r-z<=m)return true;
 return false;
}

assert.equal(ov.length,36);
// Independent generating-function count, one geometric-series factor for every site/size.
for(const w of ov){
 const coefficients=Array(w.t+1).fill(0);coefficients[0]=1;
 for(let loc=0;loc<2*w.i+1;loc++)for(let z=1;z<=w.t;z++)
   for(let t=z;t<=w.t;t++)coefficients[t]+=coefficients[t-z];
 assert.equal(modes.filter(v=>v.b===w.b&&v.i===w.i).length,coefficients[w.t]);
}
assert.equal(modes.length,2283);
for(let mm=24;mm<=32;mm++)
 assert(49-Math.floor(49*(mm-24)/(mm-23))>32-mm);
const deficit=(Q,m)=>Q*m-Q*(Q-1)/2;
function protect(Y,U,t,K) {assert(Y>=U&&K<=2*(Y-U+1-t),JSON.stringify({Y,U,t,K}));}
function nonpos(w,Q,m){
 if(Q===H&&m<=25){assert(m===24||deficit(Q,m)===49);return 'regular-global';}
 if(w.tOut>0&&H-Q>=2*w.tOut){
  const S=Q-(w.vOut-1);
  if(S>=w.C+a+w.r&&S>2*a-1+Math.max(0,2*(w.o0+w.r)-1))return 'dense-tail';
 }
 const z=H-Q,t=w.tOut,s0=w.vOut;
 if(t>0&&z>=s0){
   const bad=z*(s0-1)-z*(z-1)/2,D=deficit(Q,m),h=16-t;
   for(let k=0;k<=h&&k+bad<Q;k++){
     if((k+1)*(m-h+1-bad)-k*(k+1)/2<=D)continue;
     if(Q-1-m-bad-k<h||Q-1-m<h+1||m<h+a)continue;
     if(Math.floor(D/(m-h-a+1))+bad+k<Q){return 'tail-greedy';}
   }
 }
 if(m>=w.C){
  const sIn=(w.vOut>0&&H-Q===2*w.vOut-1)?0:Math.min(w.vOut,Q-1-m);
  const D=a+w.b+w.tIn+sIn;
  if(m>=D&&Math.floor((Q*m-Q*(Q-1)/2)/(m-D+1))+Math.max(0,2*w.o0-1)<m&&Q-1-m-w.b-w.tIn-w.ii-w.inside-sIn>=w.r)return 'late';
 }
 return '';
}
const tri=v=>v*(v+1)/2;
function possible(w,m,x,s,k,cap,D,O,capO){
 for(let q=k;q<=cap;q++)for(let o=Math.max(O,q-1);o<=capO&&m-1-o+q>=D;o++)
  if(!allocation(w,m,x,q,o,s))return false;
 return true;
}

const scoreMemo=new Map();
// Bound cross edges assuming all rows fail every implemented seating mode.
function exactCross(w,Q,m,x,s){
 const key=[Q,m,w.C,w.r,w.o0,w.b,w.ii,w.tIn,w.inside,w.vOut].join();
 if(scoreMemo.has(key))return scoreMemo.get(key);
 const sat=w.vOut>0&&H-Q===2*w.vOut-1;
 const sIn=sat?0:s,D0=a+w.b+w.tIn+sIn,B=w.b+w.tIn+w.ii+w.inside+sIn;
 const u=[];
 for(let d=0;d<m;d++){
   const o=m-1-d;
   let q=Math.min(x,m-d);
   for(;q>=0;q--){
     if(m>=w.C&&o>=w.o0&&d+q>=D0&&Q-1-d-q-B>=w.r)continue;
     if(allocation(w,m,x,q,o,s))continue;
     break;
   }
   u.push(q);
 }
 const vmax=degreeSumBound(m,u); 
 let vmin=x*(x+1)/2;
 if(w.ii>=2&&s<x){
   const neg=[];
   for(let d=0;d<x;d++){
     let q=d+1;
     for(;q<=m;q++){
       let good=false;
       for(let alpha=0;alpha<=Math.min(a,d)&&!good;alpha++)for(let beta=0;beta<=Math.min(w.r,x-1-d);beta++)
        if(alpha+beta+s<=x-1&&a-alpha<=m-q&&w.o0+w.r-beta<=q&&w.C-1+a-alpha+w.r-beta<=m){good=true;break;}
       if(!good)break;
     }
     neg.push(-q);
     if(q>m)neg[d]=null;
   }
   // Optimize m−q rather than −q to keep DP values nonnegative.
   vmin=x*m-degreeSumBound(x,neg.map(q=>q===null?-1:q+m));
 }
 const gap=vmin-vmax;scoreMemo.set(key,gap);return gap;
}
function degreeSumBound(m,u){
 const target=m*(m-1)/2;
 // Sort the induced indegrees. For each cardinality k all degree prefixes have sum ≥ choose(k,2).
 // Bucket all equal degrees and add a run at once. The final prefix test implies all intervening
 // prefix tests in that run by concavity of linear mass minus choose(k,2).
 const n=target+1;
 const old=new Int16Array((m+1)*n); old.fill(-32767);old[0]=0;
 const nxt=new Int16Array(old.length);
 for(let d=0;d<m;d++)if(u[d]>=0){
   nxt.set(old);
   for(let c=0;c<m;c++)for(let mass=c*(c-1)/2;mass<=Math.min(target,c*d);mass++){
     const base=old[c*n+mass];if(base<0)continue;
     for(let k=1;k+c<=m&&mass+k*d<=target;k++){
       const nc=c+k,nm=mass+k*d;
       if(nm<nc*(nc-1)/2||nm+(m-nc)*d>target)continue;
       const j=nc*n+nm,z=base+k*u[d];if(nxt[j]<z)nxt[j]=z;
     }
   }
   old.set(nxt);
 }
 return old[m*n+target];
}

let degreeControls=0;
for(let n=1;n<=6;n++){
 const edges=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)edges.push([i,j]);
 const hist=new Set();
 for(let m=0;m<(1<<edges.length);m++){
   const d=Array(n).fill(0);
   for(const [k,[i,j]] of edges.entries())d[((m>>k)&1)?i:j]++;
   hist.add(d.sort((a,b)=>a-b).join(','));
 }
 for(let t=0;t<24;t++){
   const u=Array.from({length:n},(_,i)=>(19*t+7*i*i+5*i*t)%13-2);
   let ans=-32767;
   for(const h of hist){
     const d=h.split(',').map(Number);
     if(d.some(i=>u[i]<0))continue;
     ans=Math.max(ans,d.reduce((s,i)=>s+u[i],0));
   }
   assert.equal(degreeSumBound(n,u),ans);degreeControls++;
 }
}
assert.equal(degreeControls,144);
const fails={}, stats={}, handled=new Set(), unhandled=new Set();let total=0,minGap=Infinity, seen;
const add=n=>{stats[n]=(stats[n]||0)+1;handled.add(seen);};
for(const w of modes)for(let Q=H-Math.max(0,2*w.vOut-1);Q<=H;Q++)for(let m=Math.ceil((Q-1)/2);m<Q;m++){
 total++;seen=[w.b,w.i,JSON.stringify(w.arr)].join('|');
 const x=Q-1-m,s=Math.min(x,w.vOut), C=w.C, minX=Math.max(1,C+a-m);
 const override=nonpos(w,Q,m);if(override){add(override);continue;}
 if(m===C){
  const cap=x-w.r, d=2*(m-cap-1)+1;
  const delta=tri(x)-m*(a-1)-Math.max(0,d)*(x-a+1);
  if(delta>0&&cap>=a&&possible(w,m,x,s,a,cap,a,w.o0,m-1)){add('boundary');continue;}
 }
 if(m>C){
  let found=false;
  if(m>=C+a){
   for(let I=a;I<=a+3&&!found;I++)for(let O=w.o0;O<=w.o0+w.r&&!found;O++){
    if(2*I-1+Math.max(0,2*O-1)>=m)continue;
    let ok=true;
    for(let q=0;q<=x&&ok;q++)for(let o=Math.max(O,q-1);o<m&&m-1-o>=I;o++)
     if(!allocation(w,m,x,q,o,s)){ok=false;break;}
    if(ok){add('strong-deg');found=true;}
   }
   if(found)continue;
  }
  const cmax=x-Math.max(0,w.r-(m-C));
  for(let k=minX;k<=a&&!found;k++)for(let cap=cmax;cap>=k&&cap>=cmax-3&&!found;cap--)for(let I=a;I<=a+3&&!found;I++)
   for(let O=w.o0;O<=w.o0+w.r&&!found;O++)for(let z=0;z<=3&&!found;z++){
    let bound=m*(k-1)+tri(I-k)+Math.max(0,2*O-1)*Math.max(0,O-k+1);
    if(cap<x)bound+=Math.max(0,2*(m-cap-1)+1)*(x-k+1);
    if(z)bound+=(2*z-1)*(x-k+1);
    if(bound>=tri(x))continue;
    if(!possible(w,m,x,s,k,cap,I,O,m-1-z))continue;
    found=true;add('cross');minGap=Math.min(minGap,tri(x)-bound);
   }
  if(found)continue;
 }
 const g=exactCross(w,Q,m,x,s);if(g>0){add('exact-score');minGap=Math.min(minGap,g);continue;}
 unhandled.add(seen);
 let k=[w.b,w.i,w.o0,w.C,w.r,w.vOut,w.tOut,Q,m].join(',');
 (fails[k]??=[]).push(w.arr.map(x=>x.where+'='+x.z).join(' '));
}
assert.equal(total,94440);assert.equal(handled.size,2283);assert.equal(Object.values(fails).reduce((a,v)=>a+v.length,0),3710);assert.equal(Object.keys(fails).length,102);
console.log(JSON.stringify({degreeControls,profilesFullyCovered:2283-unhandled.size,profilesWithOpenRows:unhandled.size,failCount:Object.values(fails).reduce((a,v)=>a+v.length,0), failKeys:Object.keys(fails).length, failBy:Object.entries(fails).reduce((a,[k,v])=>{const b=k.split(',')[0];a[b]=(a[b]||0)+v.length;return a},{}), pairs:Object.entries(fails).reduce((a,[k,v])=>{const b=k.split(',').slice(0,2).join(',');a[b]=(a[b]||0)+v.length;return a},{})}));
console.log(JSON.stringify({overflow:ov.map(w=>[w.b,w.i,w.d,w.t]),modes:modes.length,total,stats,minGap}));
if(process.argv.includes('--open'))for(const [k,v] of Object.entries(fails))console.log('OPEN',k,JSON.stringify(v));
console.log('D18-N26-SCOPED-PASS: listed uncovered modes are not certified');
