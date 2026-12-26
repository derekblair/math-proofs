const assert=require("node:assert/strict");
const N=4, vs=Array.from({length:N},(_,i)=>i),
seg=[[0,4,2],[0,5,6,3],[1,7,3]], edges=[[0,1],[1,2],[2,3],...seg.flatMap(p=>p.slice(1).map((v,i)=>[p[i],v]))];
const names={};edges.forEach(([a,b],i)=>{names[a+","+b]=i;});
let counts={},nonzero={},repeated=0;
const add=(h,k,v)=>h.set(k,(h.get(k)||0)+v);
for(let seed=1;seed<=32;seed++){
 let st=seed;const rng=()=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return st;};
 const support=vs.map(()=>vs.map(()=>0));for(let i of vs)for(let j of vs)if(j>i)support[j][i]=support[i][j]=seed%4===0?1:((rng()>>>26)%5!==0);
 const num=()=>((rng()>>>24)%5)-2;
 const un=Array.from({length:8},()=>vs.map(num)),W=edges.map(()=>vs.map(a=>vs.map(b=>support[a][b]?num():0)));
 const F=(a,b,x,y)=> names[a+","+b]===undefined?W[names[b+","+a]][y][x]:W[names[a+","+b]][x][y];
 const path=(p,a,b)=>{let q=vs.map(x=>+(x===a));for(let j=1;j<p.length;j++)q=vs.map(y=>vs.reduce((s,x)=>s+q[x]*F(p[j-1],p[j],x,y),0)*(j+1<p.length?un[p[j]][y]:1));return q[b];};
 const P=seg.map(p=>vs.map(a=>vs.map(b=>path(p,a,b))));
 const listMasks=[Array.from({length:4},()=>vs),...Array.from({length:16},(_,m)=>vs.map((_,i)=>vs.filter(x=>x!==((m+i+seed)%N))))];
 for(const Ds of listMasks){
  const im=Array(8);let literal=0,rep=0;
  function brute(i,z){if(i===8){literal+=z;if(new Set(im).size!==8)rep+=z;return;}
    for(const x of (i<4?Ds[i]:vs)){let v=z*un[i][x];for(const [a,b] of edges){if(a===i&&b<i)v*=F(a,b,x,im[b]);if(b===i&&a<i)v*=F(a,b,im[a],x);}
      if(v){im[i]=x;brute(i+1,v);}}}
  brute(0,1);if(rep)repeated++;
  const main=(a,b,c,d)=>un[0][a]*un[1][b]*un[2][c]*un[3][d]*F(0,1,a,b)*F(1,2,b,c)*F(2,3,c,d)*P[0][a][c]*P[1][a][d]*P[2][b][d];
  function pathEnumerated(){let z=0;for(const b of Ds[1])for(const c of Ds[2])if(support[b][c])for(const a of Ds[0])if(support[a][b])for(const d of Ds[3])if(support[c][d])z+=main(a,b,c,d);return z;}
  function virtual(i,j,x,y){if(i>j)return virtual(j,i,y,x);return j-i===1?F(i,j,x,y):P[i===0?(j===2?0:1):2][x][y];}
  function meta(i){const j=i+1,[h,k]=vs.filter(x=>x!==i&&x!==j); let sum=0;
    for(const x of Ds[i])for(const y of Ds[j])if(support[x][y])for(const u of Ds[h])for(const v of Ds[k])
      sum+=F(i,j,x,y)*un[i][x]*un[j][y]*(virtual(i,h,x,u)*virtual(j,h,y,u)*un[h][u])*(virtual(i,k,x,v)*virtual(j,k,y,v)*un[k][v])*virtual(h,k,u,v);
    return sum;
  }
  function pin(j){let z=0;const pr=vs.filter(x=>x!==j); for(const a of Ds[j]){let loc=0;
    for(const x of Ds[pr[0]])for(const y of Ds[pr[1]])for(const u of Ds[pr[2]]){const m={};[x,y,u].forEach((v,i)=>m[pr[i]]=v);
      loc+=pr.reduce((t,i)=>t*un[i][m[i]]*virtual(j,i,a,m[i]),1)*virtual(pr[0],pr[1],x,y)*virtual(pr[0],pr[2],x,u)*virtual(pr[1],pr[2],y,u);}
    z+=loc*un[j][a];}return z;
  }
  function side(rev,t){const [a,b,c,d]=rev?[3,2,1,0]:vs;const ac=rev?seg[2].slice().reverse():seg[0], p=(x,y)=>path(ac,x,y);
    let ans=0;for(const y of Ds[b])for(const v of Ds[d]){
     const l=vs.map(x=>Ds[a].includes(x)&&support[x][y]?un[a][x]*virtual(a,b,x,y)*virtual(a,d,x,v):0),
        r=vs.map(u=>Ds[c].includes(u)&&support[u][y]&&support[u][v]?un[c][u]*virtual(b,c,y,u)*virtual(c,d,u,v):0);
     const size=Ds[c].filter(u=>support[u][y]&&support[u][v]).length;
     let dot=0;
     if(size<=t){for(const x of vs)for(const u of vs)dot+=l[x]*p(x,u)*r[u];}
     else {let q=l;for(let j=1;j<ac.length;j++)q=vs.map(u=>vs.reduce((s,x)=>s+q[x]*F(ac[j-1],ac[j],x,u),0)*(j+1<ac.length?un[ac[j]][u]:1));dot=vs.reduce((s,u)=>s+q[u]*r[u],0);}
     ans+=dot*un[b][y]*un[d][v]*virtual(b,d,y,v);
    }return ans;
  }
  function tag(H){let L=new Map(),R=new Map();
   for(const a of Ds[0])for(const b of Ds[1])if(support[a][b])for(const u of vs)if(support[a][u])for(const c of Ds[2])if(support[b][c])add(L,[b,c,u].join(),un[0][a]*F(0,1,a,b)*P[0][a][c]*F(0,5,a,u));
   for(const d of Ds[3])for(const c of Ds[2])if(support[c][d])for(const v of vs)if(support[d][v])for(const b of Ds[1])if(support[b][c])add(R,[b,c,v].join(),un[3][d]*F(2,3,c,d)*P[2][b][d]*F(6,3,v,d));
   const w=(b,c,u,v)=>F(1,2,b,c)*un[1][b]*un[2][c]*un[5][u]*un[6][v]*F(5,6,u,v);
   let a=0,b=0,c=0;
   for(const [k,x] of L){const [i,j,u]=k.split(",").map(Number);
    if(!H[0].includes(u))for(const v of vs)if(support[u][v])a+=x*(R.get([i,j,v].join())||0)*w(i,j,u,v);}
   for(const [k,y] of R){const [i,j,v]=k.split(",").map(Number);
    if(!H[1].includes(v))for(const u of H[0])if(support[u][v])b+=y*(L.get([i,j,u].join())||0)*w(i,j,u,v);}
   for(const u of H[0])for(const v of H[1])if(support[u][v])for(const i of Ds[1])for(const j of Ds[2])if(support[i][j])
    c+=(L.get([i,j,u].join())||0)*(R.get([i,j,v].join())||0)*w(i,j,u,v);
   return [a,b,c];
  }
  const tags=(a,b)=>tag([a,b]).reduce((x,y)=>x+y);
  const vals={path:pathEnumerated(),metaAB:meta(0),metaBC:meta(1),metaCD:meta(2),pinB:pin(1),pinC:pin(2),AC_light:side(false,N),AC_heavy:side(false,-1),AC_mix:side(false,2),BD_light:side(true,N),BD_heavy:side(true,-1),BD_mix:side(true,2),AD_all_low:tags([],[]),AD_left_high:tags(vs,[]),AD_all_high:tags(vs,vs),AD_mixed:tags([0,2],[1,3])};
  for(const [n,v] of Object.entries(vals)){assert.equal(v+0,literal+0,n);counts[n]=(counts[n]||0)+1;nonzero[n]=(nonzero[n]||0)+(literal!==0);}
 }
}
assert(repeated&&Object.values(nonzero).every(Boolean));
console.log(JSON.stringify({counts,nonzero,repeatLabelFixtures:repeated,total:Object.values(counts).reduce((x,y)=>x+y)}));
