const assert=require("node:assert/strict"),V=Array.from({length:8},(_,i)=>i),pairs=V.slice(0,5).flatMap(i=>V.slice(0,5).filter(j=>j>i).map(j=>[i,j]));
const pair=(a,b)=>a<b?a+","+b:b+","+a;
let checks=0,nz=[0,0,0],cuts=0,zeros=0,multiple=0,filtered=0;
for(let seed=1;seed<=40;seed++){
 let st=seed;const rng=()=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return st>>>23;};
 const F=V.map(()=>V.map(()=>false));
 for(const a of V)for(const b of V)if(a<b)F[a][b]=F[b][a]=(seed%5===0||rng()%5!==0);
 const E=V.flatMap(a=>V.filter(b=>b>a&&F[a][b]).map(b=>[a,b])),N=a=>V.filter(b=>F[a][b]);
 const C=E.map(([a,b])=>N(a).filter(x=>F[b][x]));
 const u=pairs.map(()=>V.map(()=>V.map(()=>rng()%5-2))),w=V.slice(0,5).map(()=>V.map(()=>rng()%5-2));
 const valid=(i,j,a,b)=>F[a][b];
 for(const D of [V.slice(0,5).map(()=>V),V.slice(0,5).map(i=>V.filter(x=>x!==((seed+2*i)%8)))]){
  const im=[];
  function score(){return w.reduce((z,v,i)=>z*v[im[i]],1)*u.reduce((z,v,i)=>z*v[im[pairs[i][0]]][im[pairs[i][1]]],1);}
  function all(f,i=0){if(i===5){f();return;}for(const a of D[i])if(im.slice(0,i).every(b=>F[a][b])){im[i]=a;all(f,i+1);}}
  let target=0;all(()=>target+=score());
  for(const T of [1,3,4,8])for(const U of [1,4,7]){
   let strong=new Set(E.map(([a,b],i)=>C[i].length>=T?pair(a,b):null).filter(x=>x!==null));
   let todo=new Set(E.map((e,i)=>strong.has(pair(...e))?i:-1).filter(i=>i>=0)),owners=[];
   while(todo.size){let best=-1, hit=[];
    for(const p of V){const H=[...todo].filter(i=>C[i].includes(p));if(H.length>hit.length){best=p;hit=H;}}
    assert(best>=0&&hit.length>0);for(const i of hit)todo.delete(i);
    owners.push({p:best,h:hit.map(i=>E[i]),by:new Set(hit.map(i=>pair(...E[i])))});
   }
   if(owners.length>1)multiple++;
   assert.equal(owners.reduce((z,x)=>z+x.h.length,0),strong.size);
   function small(){let acc=0;
    const r=D.map((d,i)=>[Math.max(...d.map(x=>N(x).length)),i]).sort((a,b)=>a[0]-b[0])[0][1];
    const ix=V.slice(0,5).filter(i=>i!==r);
    const weak=(a,b)=>F[a][b]&&!strong.has(pair(a,b));
    for(const v of D[r]){
      const ds=ix.map(i=>D[i].filter(x=>weak(x,v)));im[r]=v;
      function rec(t){if(t===4){acc+=score();return;}for(const x of ds[t])if(ix.slice(0,t).every(i=>weak(x,im[i]))){im[ix[t]]=x;rec(t+1);}}
      rec(0);
    }return acc;
   }
   function big(onlyAssigned){let ans=[0,0];
    for(const {p,h,by} of owners){
     const S=N(p),has=new Set(S), d=V.map(x=>N(x).filter(v=>has.has(v)).length);
     const local=onlyAssigned?h:E.filter(([a,b])=>has.has(a)&&has.has(b));
     if(!onlyAssigned&&local.length>h.length)filtered++;
     for(let k=0;k<pairs.length;k++){
      const [i,j]=pairs[k],os=V.slice(0,5).filter(a=>a!==i&&a!==j);
      for(const e of local)for(const [a,b] of [e,[e[1],e[0]]]){
       if(!by.has(pair(a,b))||!D[i].includes(a)||!D[j].includes(b))continue;
       im[i]=a;im[j]=b;
       function rec(t){if(t===3){
        if(pairs.slice(0,k).some(([i,j])=>strong.has(pair(im[i],im[j]))))return;
        const sc=score();if(!sc)zeros++;
        ans[+!os.every(i=>d[im[i]]>=U)]+=sc;return;}
        const r=os[t];for(const x of D[r])if(d[x]>=2&&F[x][a]&&F[x][b]&&os.slice(0,t).every(i=>F[x][im[i]])){im[r]=x;rec(t+1);}
       }
       rec(0);
      }
     }
    }return ans;
   }
   function groupedLow(){
    let total=0;
    const ku=(i,j)=>pairs.findIndex(([a,b])=>a===Math.min(i,j)&&b===Math.max(i,j));
    for(const {p,h} of owners){
     const S=new Set(N(p)),d=V.map(v=>N(v).filter(a=>S.has(a)).length);
     for(let k=0;k<pairs.length;k++){
      const [i,j]=pairs[k],os=V.slice(0,5).filter(r=>r!==i&&r!==j);
      const fac=(s,t,a,b)=>{
       const q=ku(s,t); if(!F[a][b]||(q<k&&strong.has(pair(a,b))))return 0;
       return s<t?u[q][a][b]:u[q][b][a];
      };
      for(const r of os)for(const v of D[r]){
       if(d[v]<2||d[v]>=U)continue;
       const [s,t]=os.filter(h=>h!==r);
       const dom=h=>D[h].filter(a=>F[v][a]&&(h>r||d[a]>=U));
       const rows=h.flatMap(([a,b])=>[[a,b],[b,a]]).filter(([a,b])=>F[v][a]&&F[v][b]&&D[i].includes(a)&&D[j].includes(b));
       const vx=h=>a=>w[h][a]*fac(r,h,v,a);
       const xs=dom(s),ys=dom(t);
       for(const [a,b] of rows){
        const p0=vx(i)(a)*vx(j)(b)*fac(i,j,a,b)*w[r][v];
        const aa=xs.map(x=>vx(s)(x)*fac(i,s,a,x)*fac(j,s,b,x));
        const bb=ys.map(y=>vx(t)(y)*fac(i,t,a,y)*fac(j,t,b,y));
        for(let x=0;x<xs.length;x++)for(let y=0;y<ys.length;y++)total+=p0*aa[x]*bb[y]*fac(s,t,xs[x],ys[y]);
       }
      }
     }
    }
    return total+0;
   }
   const a=small(),p=big(true),q=big(false);
   assert.deepEqual(p.map(x=>x+0),q.map(x=>x+0));assert.equal(a+p[0]+p[1]+0,target+0);
   assert.equal(groupedLow(),p[1]+0);
   [a,...p].forEach((x,i)=>nz[i]+=(x!==0));
   checks++;
  }
 }
}
assert(nz.every(Boolean)&&multiple&&filtered&&zeros);
console.log(JSON.stringify({checks,nonzeroWeakHighLow:nz,multipleOwnerFixtures:multiple,strictEntryMaskReductions:filtered,zeroWeightedLiveAssignments:zeros}));
