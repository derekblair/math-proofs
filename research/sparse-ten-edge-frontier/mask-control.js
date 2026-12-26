// Independent signed ten-edge mask control, seed 1955927.
// Only the driver is adapted for Node; the run function is the exact tested source.
// Replay: node ten-edge-six-core-control.js
const run = () => {
const V=[0,1,2,3,4,5,6,7], low=V.slice(0,4), high=V.slice(4), n=V.length;
const S={
 k33:[[0,1],...Array.from({length:3},(_,a)=>Array.from({length:3},(_,b)=>[a,b+3])).flat()],
 k24:[[2,3],[4,5],...Array.from({length:2},(_,a)=>Array.from({length:4},(_,b)=>[a,b+2])).flat()],
 prism:[[0,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,5],[0,4]]
};
const sum=(Xs,f)=>Xs.reduce((s,x)=>s+f(x),0);
const product=(Xs,f)=>Xs.reduce((s,x)=>s*f(x),1);
const tuples=(Xs,f,arr=[])=>Xs.length?sum(Xs[0],x=>tuples(Xs.slice(1),f,[...arr,x])):f(...arr);
const pairs=(Xs,Ys)=>Xs.flatMap(x=>Ys.map(y=>[x,y]));
const table=(X,Y,Z,f)=>{const T=new Map;for(const x of X)for(const y of Y)for(const z of Z){const v=f(x,y,z);if(v)T.set(`${x},${y},${z}`,v);}return T;};
const accumulate=(T,k,v)=>T.set(k,(T.get(k)||0)+v);
const value=(T,x,y,z)=>T.get(`${x},${y},${z}`)||0;
let state=1955927;
const random=k=>(((state=Math.imul(state,1664525)+1013904223)|0)>>>8)%k;
const stats={};
for(let trial=0;trial<9;trial++){
 const adj=V.map(()=>V.map(()=>false));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)adj[i][j]=adj[j][i]=trial%3===0||random(5)>=2;
 for(const [type,E] of Object.entries(S)){
  const F=new Map(E.map(([i,j])=>[`${i},${j}`,V.map(v=>V.map(u=>adj[v][u]?random(7)-3:0))]));
  const w=(i,j,x,y)=>i<j?F.get(`${i},${j}`)[x][y]:F.get(`${j},${i}`)[y][x];
  const raw=xs=>product(E,([i,j])=>w(i,j,xs[i],xs[j]));
  function pinned(D,l,r){
   return sum(D[l],u=>sum(D[r],v=>{const b=w(l,r,u,v);if(!b)return 0;
    const domains=D.map((X,i)=>i===l?[u]:i===r?[v]:X.filter(x=>(!E.some(([a,z])=>(a===i&&z===l)||(a===l&&z===i))||adj[u][x])&&(!E.some(([a,z])=>(a===i&&z===r)||(a===r&&z===i))||adj[v][x])));
    if(domains.some(X=>!X.length))return 0;
    return tuples(domains,(...xs)=>raw(xs));
   }));
  }
  function k24(D,L){
   const core=(a,b,u,v)=>w(a,b,u,v);
   const chain=(a,b,u,v,x,y)=> w(0,a,x,u)*w(0,b,x,v)*w(1,a,y,u)*w(1,b,y,v);
   const pairSets=[[2,3],[4,5]];
   if(L[0]&&L[1]){
    const four=pairSets.map(([a,b])=>{const A=D[a],B=D[b], f= new Map; for(const x of D[0])for(const y of D[1]){
     const p=tuples([A.filter(u=>adj[x][u]),B.filter(v=>adj[x][v])],(u,v)=>core(a,b,u,v)*chain(a,b,u,v,x,y));
     if(p)f.set(`${x},${y}`,p);
    }return f;});
    return sum([...four[0]],([k,v])=>v*(four[1].get(k)||0));
   }
   if(!L[0]&&!L[1]){
    return tuples(D.slice(0,2),(x,y)=>product(pairSets,([a,b])=>{
     const e=pairs(D[a],D[b]).filter(([u,v])=>adj[u][v]);
     return sum(e,([u,v])=>(core(a,b,u,v)*w(0,a,x,u)*w(0,b,x,v))*(w(1,a,y,u)*w(1,b,y,v)));
    }));
   }
   const l=L[0]?0:1, r=l^1;
   return sum(D[l],u=>sum(D[r],v=>product(pairSets,([a,b])=>{
    const A=D[a].filter(x=>adj[u][x]),B=D[b].filter(y=>adj[u][y]);
    const X=x=>w(r,a,v,x),Y=y=>w(r,b,v,y);
    const mat=(x,y)=>w(l,a,u,x)*core(a,b,x,y)*w(l,b,u,y);
    return sum(A,x=>X(x)*sum(B,y=>mat(x,y)*Y(y)));
   })));
  }
  function k33(D,L){
   const B=[3,4,5], Epair=pairs(D[0],D[1]).filter(([u,v])=>adj[u][v]);
   const F=(j,u,v,a)=>sum(D[j],b=>w(0,j,u,b)*w(1,j,v,b)*w(2,j,a,b));
   const T=(A)=>{const U=new Map;for(const a of A){
    const J=B.map(j=>D[j].filter(b=>adj[a][b]));
    tuples(J,(b,c,d)=>{accumulate(U,`${b},${c},${d}`,w(2,3,a,b)*w(2,4,a,c)*w(2,5,a,d));return 0;});
   }return U;};
   if(!L[2]){
    const profiles=B.map(j=>{const Fp=new Map;
     if(L[j])for(const b of D[j])for(const [u,v] of Epair)if(adj[u][b]&&adj[v][b])for(const a of D[2])if(adj[a][b])accumulate(Fp,`${u},${v},${a}`,w(0,j,u,b)*w(1,j,v,b)*w(2,j,a,b));
     else {}
     if(!L[j])for(const [u,v] of Epair)for(const a of D[2])accumulate(Fp,`${u},${v},${a}`,F(j,u,v,a));
     return Fp;
    });
    return sum(Epair,([u,v])=>w(0,1,u,v)*sum(D[2],a=>product(profiles,X=>value(X,u,v,a))));
   }
   if(L[0]||L[1]){
    const p=L[0]?0:1,q=p^1, smallB=B.find(j=>L[j]);
    if(smallB!==undefined)return pinned(D,p,smallB);
    const U=T(D[2]);
    return sum(D[p],u=>{
     const Y=D[q].filter(v=>adj[u][v]), J=B.map(j=>D[j].filter(b=>adj[u][b]));
     return tuples(J,(b,c,d)=>value(U,b,c,d)*product(B,(j)=>w(p,j,u,[b,c,d][j-3]))*sum(Y,v=>w(p,q,u,v)*product(B,j=>w(q,j,v,[b,c,d][j-3]))));
    });
   }
   const U=T(D[2].filter(a=>a%2===0));
   const A=sum([...U],([key,v])=>{const bs=key.split(',').map(Number);
    const X=x=>product(B,j=>w(0,j,x,bs[j-3])),Y=y=>product(B,j=>w(1,j,y,bs[j-3]));
    return v*sum(D[0],x=>X(x)*sum(D[1],y=>w(0,1,x,y)*Y(y)));
   });
   const Bbig=sum(D[2].filter(a=>a%2===1),a=>sum(Epair,([u,v])=>w(0,1,u,v)*product(B,j=>F(j,u,v,a))));
   return A+Bbig;
  }
  function prism(D,L){
   const cols=[[0,3],[1,4],[2,5],[0,4]];
   const ll=cols.find(([i,j])=>L[i]&&L[j]);
   if(ll)return pinned(D,...ll);
   const sig=[4,3,5,1,0,2];
   const evalCase=(p,partial)=>{
    const [a,b,c,x,y,z]=p, W=(i,j,u,v)=>w(i,j,u,v);
    const highCorner=(aa,cc,xx,yy)=>W(a,c,aa,cc)*W(a,x,aa,xx)*W(a,y,aa,yy)*W(x,y,xx,yy);
    const U=(aa,cc,yy)=>sum(D[b],bb=>W(b,a,bb,aa)*W(b,c,bb,cc)*W(b,y,bb,yy));
    const T=(cc,xx,yy,Z=D[z])=>sum(Z,zz=>W(z,c,zz,cc)*W(z,x,zz,xx)*W(z,y,zz,yy));
    if(L[a]){
     if(L[c]){
      return sum(D[a],aa=>sum(D[c].filter(cc=>adj[aa][cc]),cc=>{
       const X=D[x].filter(xx=>adj[aa][xx]),Y=D[y].filter(yy=>adj[aa][yy]),Z=D[z].filter(zz=>adj[cc][zz]);
       return tuples([X,Y],(xx,yy)=>highCorner(aa,cc,xx,yy)*U(aa,cc,yy)*T(cc,xx,yy,Z));
      }));
     }
     const tableT=table(D[c],D[x],D[y],T);
     return sum(D[a],aa=>tuples([D[c],D[x],D[y]].map(R=>R.filter(i=>adj[aa][i])),(cc,xx,yy)=>highCorner(aa,cc,xx,yy)*U(aa,cc,yy)*value(tableT,cc,xx,yy)));
    }
    if(L[b]&&L[c]){
     const tensor=(aa,yy,zz)=>{
      const B0=D[b].filter(u=>u%2===0),B1=D[b].filter(u=>u%2!==0),C0=D[c].filter(u=>u%2===0),C1=D[c].filter(u=>u%2!==0);
      const F=(bb,cc)=>W(a,b,aa,bb)*W(a,c,aa,cc)*W(b,c,bb,cc);
      const Bv=bb=>W(b,y,bb,yy),Cv=cc=>W(c,z,cc,zz);
      return tuples([B0,C0],(bb,cc)=>F(bb,cc)*Bv(bb)*Cv(cc))+
       sum(B1,bb=>Bv(bb)*sum(D[c],cc=>F(bb,cc)*Cv(cc)))+
       sum(C1,cc=>Cv(cc)*sum(B0,bb=>F(bb,cc)*Bv(bb)));
     };
     return tuples([D[a],D[y],D[z]],(aa,yy,zz)=>W(a,y,aa,yy)*W(y,z,yy,zz)*tensor(aa,yy,zz)*sum(D[x],xx=>W(a,x,aa,xx)*W(x,y,xx,yy)*W(x,z,xx,zz)));
    }
    if(L[b]&&L[x]){
     return tuples([D[a],D[y],D[c],D[z]],(aa,yy,cc,zz)=>W(a,c,aa,cc)*W(a,y,aa,yy)*W(c,z,cc,zz)*W(y,z,yy,zz)*U(aa,cc,yy)*sum(D[x],xx=>W(a,x,aa,xx)*W(x,y,xx,yy)*W(x,z,xx,zz)));
    }
    if(L[c]||L[x])return partial(sig);
    return tuples([D[a],D[c],D[x],D[y]],(aa,cc,xx,yy)=>highCorner(aa,cc,xx,yy)*U(aa,cc,yy)*T(cc,xx,yy));
   };
   const id=[0,1,2,3,4,5];
   return evalCase(L[4]?sig:id,(p)=>evalCase(p,()=>{throw Error("Uncovered mask")}));
  }
  const fn={k24,k33,prism}[type];
  stats[type]??={checks:0,nonzero:0,negative:0};
  for(let mask=0;mask<64;mask++){
   const L=V.slice(0,6).map(i=>!!(mask&(1<<i))),D=L.map(lo=>lo?low:high);
   const wanted=tuples(D,(...xs)=>raw(xs)), got=fn(D,L);
   if(wanted!==got)throw Error(JSON.stringify({type,trial,mask,wanted,got}));
   stats[type].checks++; if(wanted)stats[type].nonzero++; if(wanted<0)stats[type].negative++;
  }
 }
}
return stats;
};
console.log(JSON.stringify(run()));
