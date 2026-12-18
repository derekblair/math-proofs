let seed=69851;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
const U=[0,1,2,3,4], e=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,4],[3,5],[4,5],[3,6],[4,6]],N=U.length;
const sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0),prod=(xs,f)=>xs.reduce((s,x)=>s*f(x),1);
const V=Array.from({length:7},(_,i)=>i),tr=A=>U.map(i=>U.map(j=>A[j][i]));
function go(V,D,f,x={}){if(!V.length)return f(x);const [a,...r]=V;return sum(D[a],i=>go(r,D,f,{...x,[a]:i}));}
const cnt={}, nz={}; let diagonal=0, where=0;
for(let sample=0;sample<9;sample++){
 let S=U.map(()=>U.map(()=>0));for(const x of U)for(const y of U)if(x>y)S[x][y]=S[y][x]=sample<5||rnd()%6!==0?1:0;
 const NB=S.map(r=>U.filter(x=>r[x])),W=V.map(()=>[]),u=V.map(()=>U.map(()=>((rnd()>>>13)%5)-2));
 for(const [a,b] of e){W[a][b]=S.map(row=>row.map(z=>z?((rnd()>>>13)%5)-2:0));W[b][a]=tr(W[a][b]);}
 const literal=D=>go(V,D,x=>prod(e,([a,b])=>W[a][b][x[a]][x[b]])*prod(V,i=>u[i][x[i]]));
 function verify(k,x,y){if(x!==y)throw Error([k,x,y]);cnt[k]=(cnt[k]??0)+1;if(x)nz[k]=(nz[k]??0)+1;}
 const edge=(x,y)=>x*N+y;
 const unpack=k=>[Math.floor(k/N),k%N];
 for(let bmask=0;bmask<2;bmask++) for(let amask=0;amask<2;amask++)for(let cmask=0;cmask<2;cmask++){
  const D=V.map(()=>U);D[2]=amask?[0,2,4]:[1,3];D[4]=cmask?[0,3,4]:[1,2];D[3]=bmask?[0,1]:[2,3,4];
  const direct=literal(D);
  let requests=new Map(),L=new Set(),R=new Set();
  for(const b of D[3])for(const x of NB[b])for(const y of NB[b])if(S[x][y])
   for(const p of NB[b])for(const q of NB[b]){
    if(p===q)diagonal++;
    const lk=edge(x,y),rk=edge(p,q),key=lk*N*N+rk;
    L.add(lk);R.add(rk);
    const w=u[3][b]*W[3][0][b][x]*W[3][1][b][y]*W[3][5][b][p]*W[3][6][b][q]*W[0][1][x][y]*u[0][x]*u[1][y]*u[5][p]*u[6][q];
    requests.set(key,(requests.get(key)??0)+w);
   }
  const Ul=new Map(),Vr=new Map();
  for(const a of D[2])for(const x of NB[a])for(const y of NB[a]){
   const k=edge(x,y);if(L.has(k)){if(!Ul.has(k))Ul.set(k,[]);Ul.get(k).push([a,u[2][a]*W[0][2][x][a]*W[1][2][y][a]]);}
  }
  for(const c of D[4])for(const p of NB[c])for(const q of NB[c]){
   const k=edge(p,q);if(R.has(k)){if(!Vr.has(k))Vr.set(k,[]);Vr.get(k).push([c,u[4][c]*W[4][5][c][p]*W[4][6][c][q]]);}
  }
  const get=(row,i)=>row?.find(([v])=>v===i)?.[1]??0;
  const E=W[2][4], proj=(lk,c)=>sum(U,a=>get(Ul.get(lk),a)*E[a][c]),projR=(rk,a)=>sum(U,c=>E[a][c]*get(Vr.get(rk),c));
  for(const [capL,capR] of [[0,0],[0,N],[N,0],[N,N]]){
   const totals={};let actual=0;
   for(const [k,w] of requests){
    const lk=Math.floor(k/(N*N)),rk=k%(N*N), lr=Ul.get(lk)??[],rr=Vr.get(rk)??[];
    let val,kind;
    if(amask&&cmask){kind="HH";val=sum(D[4],c=>proj(lk,c)*get(rr,c));}
    else if(amask&&!cmask){
     if(rr.length>capR){kind="HL-heavy";val=sum(D[2],a=>projR(rk,a)*get(lr,a));}
     else{kind="HL-light";val=sum(rr,([c,v])=>v*sum(NB[c],a=>E[a][c]*get(lr,a)));}
    }else if(!amask&&cmask){
     if(lr.length>capL){kind="LH-heavy";val=sum(D[4],c=>proj(lk,c)*get(rr,c));}
     else{kind="LH-light";val=sum(lr,([a,v])=>v*sum(NB[a],c=>E[a][c]*get(rr,c)));}
    }else if(lr.length>capL&&rr.length>capR){
     kind="LL-heavy-heavy";val=sum(U,c=>proj(lk,c)*get(rr,c));
    }else if(lr.length>capL){
     kind="LL-heavy-left";val=sum(rr,([c,v])=>v*proj(lk,c));
    }else if(rr.length>capR){
     kind="LL-heavy-right";val=sum(lr,([a,v])=>v*projR(rk,a));
    }else{
     kind="LL-light";val=sum(lr,([a,v])=>v*sum(rr,([c,z])=>E[a][c]*z));
    }
    where++;
    const expectation=sum(D[2],a=>sum(D[4],c=>{
     const [x,y]=unpack(lk),[p,q]=unpack(rk);
     return u[2][a]*u[4][c]*W[0][2][x][a]*W[1][2][y][a]*W[2][4][a][c]*W[4][5][c][p]*W[4][6][c][q];
    }));
    verify(kind,val,expectation);actual+=w*val;
   }
   verify("tiny-total",actual,direct);
  }
  for(const cap of [0,1,N]){
   const z=sum(D[3],b=>{
    const mu=c=>sum(NB[b],p=>W[3][5][b][p]*u[5][p]*W[4][5][c][p])*
                sum(NB[b],q=>W[3][6][b][q]*u[6][q]*W[4][6][c][q]);
    const F=a=>u[2][a]*sum(D[4],c=>W[2][4][a][c]*u[4][c]*mu(c));
    const low=D[2].filter(a=>NB[b].filter(x=>S[x][a]).length<=cap),hi=D[2].filter(a=>!low.includes(a));
    const boundary=(x,y)=>W[0][1][x][y]*u[0][x]*u[1][y]*W[3][0][b][x]*W[3][1][b][y];
    const lowv=sum(low,a=>F(a)*sum(NB[b].filter(x=>S[x][a]),x=>sum(NB[b].filter(y=>S[y][a]),y=>boundary(x,y)*W[0][2][x][a]*W[1][2][y][a])));
    const hiv=sum(NB[b],x=>sum(NB[b],y=>boundary(x,y)*sum(hi,a=>F(a)*W[0][2][x][a]*W[1][2][y][a])));
    return u[3][b]*(lowv+hiv);
   });
   verify("pinned-restricted-triangle",z,direct);
  }
 }
}
if(!diagonal||Object.keys(cnt).length!==11||Object.keys(nz).length!==11)throw Error(JSON.stringify({cnt,nz}));
const B=1000,p=1105,h=747,j=815;
if(4*p*(p+h)+h*h>=1983*4*p|| (2*B+j)**2>=1983*4*B|| p+2*438>=1983||6000000-52500+1225>=1983*3000)throw Error("rational bounds");
console.log({cnt,nz,diagonal,where});
