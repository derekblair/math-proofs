"use strict";
function replay(){
 let seed=81751503;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const parity=x=>{let p=0;for(;x;x&=x-1)p^=1;return p;};
 const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
 const hi=x=>31-Math.clz32(x);
 function add(b,v){while(v){const i=hi(v);if(!b[i]){b[i]=v;return true;}v^=b[i];}return false;}
 function basis(vectors){const b=[];for(const v of vectors)add(b,v);return b.filter(Boolean);}
 function sp(b){let a=[0];for(const v of b)a=a.concat(a.map(x=>x^v));return a;}
 const window=(n,m,start)=>ar(m,i=>1<<((start+i)%n)).reduce((a,x)=>a|x,0);
 const label=(x,rows)=>rows.reduce((a,v,i)=>a+(parity(x&v)<<i),0);
 const stats={layouts:0,windowChecks:0,balancedWindows:0,subspaceDraws:0,surjections:0,largeQuotients:0,affineSlices:0,corruptedSlices:0,seedDirections:0,certifiedTrials:0,affinePairCounts:0};
 function sample(n,mask,r){
  const b=[],out=[];while(out.length<r){const x=rnd(1<<n)&mask;if(add(b,x))out.push(x);}return out;
 }
 function transformed(values){
   const w=values.slice();for(let d=1;d<w.length;d*=2)for(let i=0;i<w.length;i+=2*d)for(let j=0;j<d;j++){
     const x=w[i+j],y=w[i+j+d];w[i+j]=x+y;w[i+j+d]=x-y;
   }return w;
 }
 function verifySlices(n,d,ell,W,L,R,Hl,Hr){
  const mask=(1<<n)-1,H=[...Hl,...Hr],vl=basis(ar(1<<n,x=>x).filter(x=>!(x&R)&&!label(x,Hl))),
      vr=basis(ar(1<<n,x=>x).filter(x=>!(x&L)&&!label(x,Hr))),vb=[...vl,...vr];
  if(vb.length!==n-ell||Math.abs(vl.length-vr.length)>1||L+R!==mask)throw Error("balanced affine");
  const domain=sp(vb);
  const offsets=ar(1<<ell,()=>-1);for(let x=0;x<=mask;x++){const s=label(x,H);if(offsets[s]<0)offsets[s]=x;}
  const K=ell===2?1:2, error=ar(K,i=>offsets[i]^domain[(i*19+7)%domain.length]);
  const baseline=x=>BigInt(label(x,W)), S=x=>baseline(x)+(error.includes(x)?37n:0n);
  const trueP=basis(domain.filter(x=>!label(x,W)));
  const canonical=rows=>basis(sp(rows).sort((a,b)=>a-b)).sort((a,b)=>a-b).join();
  const ref=canonical(trueP),votes=new Map();
  for(let s=0;s<2*K+1;s++){
    const offset=offsets[s],table=domain.map(x=>S(x^offset)),fw=transformed(table);
    const dual=basis(ar(fw.length,x=>x).filter(x=>fw[x]!==0n));
    const subgroup=basis(domain.filter((_,i)=>!label(i,dual)));
    if(subgroup.length>=n-ell-d){
      const k=canonical(subgroup);votes.set(k,(votes.get(k)??0)+1);
    }
    const left=sp(vl),right=sp(vr),width=BigInt(n+1);
    const a=(x,m)=>BigInt(pop(x&m)+2*pop(x&m&0xaaaa)),b=(x,m)=>BigInt(2*pop(x&m&0x5555)-pop(x&m));
    const pts=right.map(x=>[a(x^(offset&R),R),b(x^(offset&R),R)]);
    let direct=0,join=0;
    for(const x of domain){const y=x^offset;direct+=+(a(y,mask)>=width&&b(y,mask)<2n);}
    for(const x of left)for(const p of pts)join+=+(a(x^(offset&L),L)+p[0]>=width&&b(x^(offset&L),L)+p[1]<2n);
    if(direct!==join)throw Error("affine weighted pair");
    stats.affinePairCounts++;stats.affineSlices++;stats.corruptedSlices+=+error.some(x=>label(x,H)===s);
  }
  if((votes.get(ref)??0)*2<=2*K+1)throw Error("clean slice majority");
  for(const v of trueP.slice(0,ell)){
    let d=0;for(let x=0;x<=mask;x++)d+=+(S(x)!==S(x^v));
    if(d>2*K)throw Error("seed");
    stats.seedDirections++;
  }
  stats.certifiedTrials++;
 }
 for(let f=0;f<246;f++){
  const special=f>=240,n=special?16:11+rnd(6),ell=special?3:2+rnd(2);
  const maxd=Math.min(n-ell-8,n-2*ell);
  if(maxd<0)continue;
  const d=special?5:rnd(maxd+1),m=Math.floor(n/2),ellL=Math.floor(ell/2),ellR=ell-ellL;
  const all=(1<<n)-1;
  const W=f%3===0?ar(d,i=>1<<i):sample(n,all,d);
  const J=basis(W).reduce((a,w)=>a|(1<<hi(w)),0);
  let found=false;
  for(let k=0;k<n;k++){
   const L=window(n,m,k),p=pop(J&L);stats.windowChecks++;
   if(Math.abs(2*p-d)<=2){found=true;stats.balancedWindows++;}
  }
  if(!found)throw Error("no balanced window");
  let seeded=false;
  for(let t=0;t<24;t++){
   const L=window(n,m,rnd(n)),R=all^L,Hl=sample(n,L,ellL),Hr=sample(n,R,ellR);
   stats.subspaceDraws++;
   if(basis([...W,...Hl,...Hr]).length===d+ell){
    stats.surjections++;
    if(special&&!seeded){verifySlices(n,d,ell,W,L,R,Hl,Hr);seeded=true;}
   }
  }
  if(special&&!seeded)throw Error("certified fixture missing");
  stats.layouts++;stats.largeQuotients+=+((d+1)*ell>n);
 }
 return stats;
}
console.log(JSON.stringify(replay()));
