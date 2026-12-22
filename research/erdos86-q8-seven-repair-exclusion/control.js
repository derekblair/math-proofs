'use strict';
const text=x=>console.log(JSON.stringify(x));
const pc=x=>x.toString(2).replace(/0/g,"").length, edge=(x,y)=>Math.min(x,y)*256+Math.max(x,y);
const all=new Map();
for(let x=0;x<256;x++)for(let i=0;i<8;i++)if(!(x>>i&1))for(let j=i+1;j<8;j++)if(!(x>>j&1)){
 const y=x^(1<<i),z=x^(1<<j),w=y^(1<<j);
 const ix=[edge(x,y),edge(x,z),edge(y,w),edge(z,w)],q={v:[x,y,z,w],ix};
 for(const e of ix){if(!all.has(e))all.set(e,[]);all.get(e).push(q);}
}
const p=d=>(d-5)*(d-6)/2;
let stats={}, survivors=[];
const seen=new Set();
function test(R,k){
 const canon=[...R].sort((a,b)=>a-b).join(",");if(seen.has(canon))return;seen.add(canon);
 let C=stats[k]??(stats[k]={total:0,E41:0,baseMasks:0,chordMasks:0,degreeChecks:0,survivors:0});++C.total;
 const rset=new Set(R), Q=[...new Set(R.flatMap(e=>all.get(e)))];
 if(Q.filter(({ix})=>ix.filter(e=>rset.has(e)).length%2).length!==41)return;
 ++C.E41;
 const V=[...new Set(R.flatMap(x=>[x>>8,x&255]))].sort((a,b)=>a-b),vr=new Map(V.map((v,i)=>[v,i])),n=V.length;
 const inside=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(pc(V[i]^V[j])===1)inside.push([i,j,edge(V[i],V[j])]);
 const imap=new Map(inside.map(([i,j,e],z)=>[e,z]));
 const chords=inside.map(([, ,e])=>e).filter(e=>!rset.has(e));
 const blocks=Q.map(q=>q.ix.filter(e=>rset.has(e)).map(e=>R.indexOf(e))).filter(a=>a.length>=2);
 const IQ=[...new Set(inside.flatMap(([i,j,e])=>all.get(e)))].filter(q=>q.ix.every(e=>imap.has(e)));
 for(let mask=0;mask<128;mask++){
  const x=Array.from({length:7},(_,j)=>mask>>j&1),a=7-x.reduce((u,v)=>u+v,0);if(a<4)continue;
  ++C.baseMasks;const M=690-2*a,margin=682-M,b=x.map((r,j)=>r?8:blocks.filter(t=>t.includes(j)&&t.every(i=>i===j||x[i])).length);
  const cap=Array.from({length:n},()=>Array(n).fill(16));
  R.forEach((e,i)=>{if(!x[i]){let u=vr.get(e>>8),v=vr.get(e&255);cap[u][v]=cap[v][u]=7+b[i];}});
  for(let z=0;z<1<<chords.length;z++){
   const A=inside.map(([i,j,e])=>[i,j,rset.has(e)?x[R.indexOf(e)]:z>>chords.indexOf(e)&1]);
   if(IQ.some(q=>q.ix.reduce((s,e)=>s+A[imap.get(e)][2],0)%2!==1 || q.ix.every(e=>A[imap.get(e)][2]^(rset.has(e)?1:0))))continue;
   ++C.chordMasks;const vals=Array.from({length:n},(_,i)=>{const l=A.filter(([u,v])=>u===i||v===i),have=l.filter(e=>e[2]).length;return Array.from({length:9},(_,d)=>d).filter(d=>d>=Math.max(8-a,have)&&d<=8-(l.length-have)&&p(d)<=3*a-11)});
   const D=Array(n);
   function run(i,pen0,pen1){
    if(i===n){++C.degreeChecks;
     for(let U=1;U<1<<n;U++){let sum=0;for(let j=0;j<n;j++)if(U>>j&1)sum+=8-2*D[j];for(const [u,v,r]of A)if((U>>u&1)&&(U>>v&1))sum+=r?2:-2;if(sum>margin)return;}
     ++C.survivors;if(survivors.length<20)survivors.push({k,V,R,a,D:[...D],blocks,A});return;
    }
    for(const d of vals[i]){if(D.slice(0,i).some((q,j)=>q+d>cap[i][j]))continue;
     const side=pc(V[i])%2,q0=pen0+(side===0?p(d):0),q1=pen1+(side?p(d):0);if(Math.max(q0,q1)>3*a-11)continue;D[i]=d;run(i+1,q0,q1);
    }
   }
   run(0,0,0);
  }
 }
}
function paths(V,R,next){if(R.length===7){test(R,new Set(V).size===8?'simple':'Euler');return;}for(let j=0;j<=next;j++){let v=V.at(-1),w=v^(1<<j),e=edge(v,w);if(!R.includes(e))paths([...V,w],[...R,e],Math.max(next,j+1));}}
paths([0],[],0);
for(const D of [[0],[0,1,0],[0,1,2]]){
 const PV=[0],PR=[];for(const v of D){let a=PV.at(-1),b=a^(1<<v);PV.push(b);PR.push(edge(a,b));}
 const need=7-D.length;
 for(let start=0;start<256;start++)if(!PV.includes(start)){
 function cyc(V,R,next){if(R.length===need){if(V.at(-1)===start)test([...PR,...R],'path'+D.length+'+cycle'+need);return;}
 for(let j=0;j<=next;j++){const a=V.at(-1),b=a^(1<<j),e=edge(a,b);
  if(PV.includes(b)||R.includes(e)||((R.length+1===need)?b!==start:V.includes(b)))continue;
  cyc([...V,b],[...R,e],Math.max(next,j+1));}
 }
 cyc([start],[],Math.max(...D)+1);
 }
}

const orb=new Uint8Array(1<<21), vals=Array(8),morph=[],A=[0,1,2,3,4,5,6,7];
function perms(i){if(i===8){morph.push(A.slice());return}for(let j=i;j<=7;j++){[A[i],A[j]]=[A[j],A[i]];perms(i+1);[A[i],A[j]]=[A[j],A[i]];}}
perms(1);
function spec(code){for(let i=1;i<=7;i++)vals[i]=code>>(3*(i-1))&7;}
let ncan={checked:0,E41:0,canonicalOrbits:0,bothOrbits:0,seen:0};const centers=new Uint8Array(256),y=Array(8);
for(let code=0;code<1<<21;code++){
 if(orb[code])continue;
 spec(code);++ncan.checked;let c=0;
 for(let i=1;i<=7;i++)for(let j=i+1;j<=7;j++)if((vals[i]===i||vals[i]===j)&&(vals[j]===i||vals[j]===j))++c;
 if(c!==4)continue;++ncan.E41;
 let odd=0;for(let i=1;i<=7;i++){y[i]=(1<<i)^(1<<vals[i]);centers[y[i]]^=1;odd+=centers[y[i]]?1:-1;}
 centers.fill(0);
 if(odd!==1&&odd!==7)continue;
 if(odd===7){let pass=false;for(let j=0;j<8;j++){const t=y[1]^(1<<j);if(y.slice(1).every(k=>pc(k^t)===1)){pass=true;break;}}
 if(!pass)continue;}
 const r=y.slice(1).map((q,i)=>edge(q,1<<(i+1)));
 if(odd===1)++ncan.canonicalOrbits;else ++ncan.bothOrbits;
 for(const p of morph){let z=0;for(let i=1;i<=7;i++)z|=p[vals[i]]<<(3*(p[i]-1));if(!orb[z]){orb[z]=1;++ncan.seen;}}
 test(r,odd===1?'oneNoncanonical':'bothNoncanonical');
}
const assert=x=>{if(!x)throw Error("exact replay")};
assert(ncan.checked===2096523&&ncan.E41===84421&&ncan.canonicalOrbits===1&&ncan.bothOrbits===0&&ncan.seen===630);
assert(JSON.stringify(stats.oneNoncanonical)==='{"total":1,"E41":1,"baseMasks":64,"chordMasks":512,"degreeChecks":8,"survivors":4}');
for(const x of survivors){
 assert(x.k==='oneNoncanonical'&&x.a===7);
 assert(JSON.stringify(x.V)==='[0,2,4,8,16,32,40,64,68,128,130]');
 assert(JSON.stringify(x.R)==='[642,1092,8,16,8232,16452,32898]');
 assert(JSON.stringify(x.D)==='[3,4,4,4,4,3,4,4,3,4,3]');
 const miss=x.A.some(([a,b,r])=>x.V[a]===0&&x.V[b]===32&&r===0);assert(miss);
}
text(ncan);

text({stats,survivors});