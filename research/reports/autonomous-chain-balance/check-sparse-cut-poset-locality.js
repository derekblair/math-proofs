"use strict";

function replaySparseCutLocality(){
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const bit=i=>1n<<BigInt(i),low=n=>bit(n)-1n;
  const assert=(p,data)=>{if(!p)throw Error(JSON.stringify(data));};
  let seed=492617280;
  const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  function count(p, allowed=low(p.length)){
    const memo=new Map([[allowed,1n]]);
    function f(mask){
      if(memo.has(mask))return memo.get(mask);
      let sum=0n;
      for(let i=0;i<p.length;i++)if((allowed&~mask&bit(i))&&!(p[i]&allowed&~mask))sum+=f(mask|bit(i));
      memo.set(mask,sum);return sum;
    }
    return f;
  }
  function make(sizes,mixed){
    const n=sizes.reduce((a,b)=>a+b,0), p=[], ends=[];
    for(const size of sizes){const before=p.length;for(let i=0;i<size;i++)p.push(low(before));ends.push(p.length);}
    let touched=0;
    for(let j=0;j+1<ends.length;j++){
      const end=ends[j], start=end-sizes[j], next=ends[j+1];
      const u=start+rand(end-start), v=end+rand(next-end);
      p[v]&=~bit(u);touched++;
      if(mixed&&rand(4)===0&&sizes[j]>=2){const w=u+1<end?u+1:start;p[v]&=~bit(w);touched++;}
    }
    return {p,ends:ends.slice(0,-1),n,touched};
  }
  function stats(p,k){
    let c=0, a=0,b=0;
    const l=seq(k).map(()=>0);
    for(let j=k;j<p.length;j++){
      let d=0;
      for(let i=0;i<k;i++)if(!(p[j]&bit(i))){d++;l[i]++;c++;}
      a=Math.max(a,d);
    }
    b=Math.max(0,...l);
    return {c,a,b};
  }
  function binom(n,k){
    let x=1n;
    for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);
    return x;
  }
  function bound({a,b,c}){
    const p=seq(c+1).map(()=>0n);p[0]=1n;
    for(let j=1;j<=c;j++)for(let i=j;i<=c;i++)p[i]+=p[i-j];
    const B=binom(a+b,a), C=p.reduce((x,y)=>x+y,0n);
    const row=Array.from({length:b+1},()=>[1n,...Array(c).fill(0n)]);
    for(let x=1;x<=a;x++)for(let y=1;y<=b;y++){
      const lastR=row[y-1],lastL=row[y];
      row[y]=seq(c+1).map(e=>lastR[e]+(e>=y?lastL[e-y]:0n));
    }
    const exact=row[b].reduce((x,y)=>x+y,0n);
    assert(exact<=B&&exact<=C,{a,b,c});
    return exact;
  }
  let graphs=0,regens=0,comparisons=0,nonvacuous=0,boundaryClipped=0,maxN=0,maxDegree=0;
  for(let t=0;t<48;t++){
    const sizes=seq(t%4?11+rand(9):34).map((_,i)=>i%11===4?8:2+rand(2));
    const {p,n,ends}=make(sizes,true);
    const spans=ends.map(k=>stats(p,k)), Bs=spans.map(s=>bound(s));
    maxN=Math.max(maxN,n);
    for(let i=0;i<n;i++){
      let d=0;for(let j=0;j<n;j++)if(i!==j&&!(p[Math.max(i,j)]&bit(Math.min(i,j))))d++;
      maxDegree=Math.max(maxDegree,d);
    }
    const W=count(p),total=W(0n);
    for(let t0=1;t0<ends.length;t0+=3){
      const k=ends[t0], before=k-spans[t0].a,f=count(p,low(k));
      let state=0n;
      for(let q=0;q<before;q++){
        const avail=seq(n).filter(i=>!(state&bit(i))&&!(p[i]&~state));
        state|=bit(avail[rand(avail.length)]);
      }
      assert(!(state&~low(k)),{t,k,before});
      assert(Bs[t0]*f(state)*W(low(k))>=W(state),{t,k});regens++;
    }
    const at=Math.floor(sizes.length/2), i=ends[at-1],j=i+1;
    const l=0, r=ends.length-1, lo=ends[l], hi=ends[r], w=hi-lo;
    const q=p.slice(lo,hi).map(x=>(x>>BigInt(lo))&low(w));
    const pp=p.slice(), qq=q.slice();
    pp[j]|=bit(i);qq[j-lo]|=bit(i-lo);
    const To=count(q)(0n),a=count(pp)(0n),b=count(qq)(0n);
    function failure(x,y,reverse){
      let t=ends[x],num=1n,den=1n;
      for(let z=x+(reverse?-1:1);reverse?z>=y:z<=y;z+=reverse?-1:1){
        const k=ends[z], d=reverse?spans[z].b:spans[z].a;
        if(reverse?t<k+d:t>k-d)continue;
        num*=Bs[z]-1n;den*=Bs[z];t=k;
      }
      return [num,den,t];
    }
    const [na,da,ta]=failure(l,at-2,false),[nb,db,tb]=failure(r,at+1,true);
    assert(ta<=ends[at-1]-spans[at-1].a&&tb>=ends[at]+spans[at].b,{t,at,ta,tb});
    const e=na*db+nb*da, denom=da*db;
    const diff=a*To-b*total, abs=diff<0n?-diff:diff;
    assert(abs*denom<=e*total*To,{t,at});
    comparisons++;if(e<denom)nonvacuous++;
    graphs++;
  }
  return {graphs,regens,comparisons,nonvacuous,maxN,maxDegree};
}
console.log(JSON.stringify(replaySparseCutLocality(),null,2));


let z=192163, rnd=n=>{z^=z<<13;z^=z>>>17;z^=z<<5;return(z>>>0)%n};
const min=(a,b)=>a[0]*b[1]<=b[0]*a[1]?a:b;
function best(cuts){
 let pre=[[1n,1n]],times=[0];
 for(const [k,a,B] of cuts){let i=times.length-1;while(times[i]>k-a)i--;
  if(i<0)throw Error('invalid input');const f=pre[i];
  pre.push(min(pre[pre.length-1],[f[0]*(B-1n),f[1]*B]));times.push(k);
 }return pre[pre.length-1];
}
let schedules=0;
for(let trial=0;trial<400;trial++){
 const n=2+rnd(12);let k=0,cuts=Array.from({length:n},()=>{k+=1+rnd(4);return [k,rnd(k+1),1n+BigInt(rnd(14))]});
 let opt=[1n,1n];for(let m=0;m<(1<<n);m++){
  let good=true,t=0,num=1n,den=1n;
  for(let j=0;j<n;j++)if(m>>j&1){const [k,a,B]=cuts[j];if(t>k-a){good=false;break}num*=B-1n;den*=B;t=k;}
  if(good){schedules++;opt=min(opt,[num,den]);}
 }
 const q=best(cuts);if(q[0]*opt[1]!==q[1]*opt[0])throw Error('bad schedule '+trial);
}
console.log(JSON.stringify({validSchedules:schedules,fixtures:400}));