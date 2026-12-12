const assert=require("node:assert/strict"),V=[0,1,2,3],A=[0,1,2],B=[3,4,5];
const S=(V,F)=>V.reduce((s,x)=>s+F(x),0), add=(T,k,w)=>T.set(k,(T.get(k)||0)+w);
const counts={},nz=[0,0];
const check=(k,a,b)=>{assert.equal(a+0,b+0,k);counts[k]=(counts[k]||0)+1;};
for(let mode=0;mode<2;mode++)for(let seed=1;seed<=24;seed++){
 const ker=mode===0?[0,1]:[2,5], core=[[0,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,5]];
 const actual=core.filter(([a,b])=>a!==ker[0]||b!==ker[1]).concat([[ker[0],6],[6,ker[1]]]);
 let state=seed;const rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state>>>24;};
 const g=V.map(()=>V.map(()=>0));for(const u of V)for(const v of V)if(u<v)g[u][v]=g[v][u]=(rng()%7!==0||seed%3===0);
 const names=new Map(actual.map((x,i)=>[x.join(),i])),rw=()=>rng()%5-2;
 const u=Array.from({length:7},()=>V.map(rw)),M=actual.map(()=>V.map(a=>V.map(b=>g[a][b]?rw():0)));
 function F(i,j,a,b){const k=names.get([i,j].join());return k===undefined?M[names.get([j,i].join())][b][a]:M[k][a][b];}
 for(const D of [Array.from({length:7},()=>V),...V.map(k=>Array.from({length:7},(_,j)=>V.filter(x=>x!==((k+j+seed)%4))))]){
  const im=[], L=(i,k,a,b)=>S(D[6],t=>u[6][t]*F(i,6,a,t)*F(6,k,t,b));
  const FF=(i,j,a,b)=>i===ker[0]&&j===ker[1]?L(i,j,a,b):j===ker[0]&&i===ker[1]?L(j,i,b,a):F(i,j,a,b);
  const sparse=(i,j)=>!(i===ker[0]&&j===ker[1]||j===ker[0]&&i===ker[1]);
  function lit(i,w){if(i===7)return w;return S(D[i],a=>{im[i]=a;let z=w*u[i][a];for(const [b,c] of actual){if(b===i&&c<i)z*=F(b,c,a,im[c]);if(c===i&&b<i)z*=F(b,c,im[b],a);}return z?lit(i+1,z):0;});}
  const litv=lit(0,1);if(litv)nz[mode]++;
  const rim=(r,a,b,c)=>u[r[0]][a]*u[r[1]][b]*u[r[2]][c]*FF(r[0],r[1],a,b)*FF(r[0],r[2],a,c)*FF(r[1],r[2],b,c);
  function push(mask,useMid){
   function side(r,s,sideBit){const T=new Map();for(const a of D[r[0]])for(const b of D[r[1]])for(const c of D[r[2]]){
     const prev=[a,b,c], z=rim(r,a,b,c);
     function rec(i,f,ix){if(i===3){add(T,ix.join(),f);return;}
      if(useMid&&i===2){for(const v of D[6])if(g[prev[i]][v])rec(i+1,f*F(r[i],6,prev[i],v),ix.concat(v));}
      else if(Boolean(mask&(1<<i))===sideBit){for(const v of D[s[i]])if(!sparse(r[i],s[i])||g[prev[i]][v])rec(i+1,f*FF(r[i],s[i],prev[i],v),ix.concat(v));}
      else rec(i+1,f,ix.concat(prev[i]));}
     if(z)rec(0,z,[]);
   }return T;}
   let f=0,X=side(A,B,true),Y=side(B,A,false);
   for(const [k,v] of X){const z=(Y.get(k)||0);f+=v*z*(useMid?u[6][+k.split(",")[2]]:1);}return f;
  }
  for(let k=0;k<8;k++)check(mode+"/mixed "+k,litv,push(k,false));
  if(mode)for(let k=0;k<4;k++)check("vertical/mid-shared "+k,litv,push(k,true));

  function hub(i,rev,sp){
    const rt=i<3?A:B,ot=i<3?B:A, i0=rt.indexOf(i),ord=[0,1,2].filter(j=>j!==i0);
    if(rev)ord.reverse();const [j,k]=ord,[a,b,c,d,o]=[rt[j],rt[k],ot[j],ot[k],ot[i0]];
    let all=0;
    for(const t of D[i]){
     const as=D[a].filter(x=>g[t][x]),bs=D[b].filter(x=>g[t][x]),os=sparse(i,o)?D[o].filter(x=>g[t][x]):D[o],T=new Map(),P=new Map();
     for(const v of D[c])for(const w of D[d]){
      if(sp&&!g[v][w])continue;
      const zo=FF(c,d,v,w)*u[c][v]*u[d][w]*S(os,s=>u[o][s]*FF(i,o,t,s)*FF(c,o,v,s)*FF(d,o,w,s));
      T.set([v,w].join(),zo);
     }
     if(sp){for(const [key,old] of T){const [v,w]=key.split(",").map(Number);
      for(const x of as)if(g[v][x])add(P,[x,w].join(),old*FF(a,c,x,v));}}
     else{for(const x of as)for(const w of D[d])P.set([x,w].join(),S(D[c],v=>FF(a,c,x,v)*(T.get([v,w].join())||0)));}
     for(const x of as)for(const y of bs){
      const f=S(D[d],w=>FF(b,d,y,w)*(P.get([x,w].join())||0));
      all+=f*FF(i,a,t,x)*FF(i,b,t,y)*u[a][x]*u[b][y]*FF(a,b,x,y)*u[i][t];}
    }return all;
  }
  for(const i of mode?[0,1,2,3,4,5]:[2,3,4,5])for(const rev of [false,true]){
   check(mode+"/hub "+i+" "+rev,litv,hub(i,rev,false));
   const p=i%3, rt=i<3?A:B,ot=i<3?B:A,I=[0,1,2].filter(j=>j!==p);if(rev)I.reverse();
   if(sparse(ot[I[0]],ot[I[1]])&&sparse(rt[I[0]],ot[I[0]]))check(mode+"/hub sparse "+i+" "+rev,litv,hub(i,rev,true));
  }
  function pinPair(i,style){const j=[0,1,2].filter(k=>i!==k), q=[j[0],j[1],j[1]+3,j[0]+3];let all=0;
   for(const a of D[i])for(const b of D[i+3])if(g[a][b]){
    const dp=q.map(k=>D[k].filter(x=>!sparse(k,k<3?i:i+3)||g[x][k<3?a:b]));
    const uv=(s,x)=>u[q[s]][x]*FF(q[s],q[s]<3?i:i+3,x,q[s]<3?a:b),
      e=(s,t,x,y)=>FF(q[s],q[t],x,y);
    let f=0;
    if(style===2){for(const x of dp[0])for(const z of dp[3])if(!sparse(q[0],q[3])||g[x][z])for(const y of dp[1])for(const w of dp[2])if(!sparse(q[1],q[2])||g[y][w])
      f+=uv(0,x)*uv(1,y)*uv(2,w)*uv(3,z)*e(0,3,x,z)*e(1,2,y,w)*e(0,1,x,y)*e(2,3,w,z);
    }else{const s=style,t=s+2,p=(s+1)%4,r=(s+3)%4;
      for(const x of dp[s])for(const y of dp[t])f+=uv(s,x)*uv(t,y)
       *S(dp[p],z=>uv(p,z)*e(s,p,x,z)*e(t,p,y,z))*S(dp[r],z=>uv(r,z)*e(s,r,x,z)*e(t,r,y,z));}
    all+=f*u[i][a]*u[i+3][b]*F(i,i+3,a,b);
   }return all;
  }
  for(const i of mode?[0,1]:[0,1,2])for(let j=0;j<3;j++)check(mode+"/pair "+i+" "+j,litv,pinPair(i,j));
  if(mode){
   for(const flip of [false,true]){let ans=0;
    for(const t of D[6]){
     const X=(a,b)=>S(D[2],c=>F(2,6,c,t)*rim(A,a,b,c)), Y=(a,b)=>S(D[5],c=>F(6,5,t,c)*rim(B,a,b,c));
     if(!flip)for(const b of D[3])for(const a of D[1])ans+=u[6][t]*S(D[0],x=>X(x,a)*F(0,3,x,b))*S(D[4],y=>Y(b,y)*F(1,4,a,y));
     else for(const b of D[4])for(const a of D[0])ans+=u[6][t]*S(D[1],x=>X(a,x)*F(1,4,x,b))*S(D[3],y=>Y(y,b)*F(0,3,a,y));
    }check("vertical/mid-pin "+flip,litv,ans);}
  }
 }
}
assert(nz.every(Boolean));console.log(JSON.stringify({cases:Object.keys(counts).length,total:Object.values(counts).reduce((a,b)=>a+b,0),nonzeroRepeatedLabelFixtures:nz}));
