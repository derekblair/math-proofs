const N=4,U=Array.from({length:N},(_,i)=>i);
const sum=(L,f)=>L.reduce((s,x)=>s+f(x),0), prod=(L,f)=>L.reduce((s,x)=>s*f(x),1);
const M=(A,B)=>U.map(x=>U.map(y=>sum(U,z=>A[x][z]*B[z][y])));
let seed=801; const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const profiles=[[2,2,3],[1,1,6],[1,2,1,4],[1,1,1,1,1,1,1,1]];
const logs={}, nonzero={};
function check(k,a,b){if(a!==b)throw Error(JSON.stringify([k,a,b]));logs[k]=(logs[k]??0)+1;if(a)nonzero[k]=(nonzero[k]??0)+1;}
function go(D,roles,f,x=[]){
 if(!roles.length)return f(x);const [i,...r]=roles;
 return sum(D[i],v=>{const z=x.slice();z[i]=v;return go(D,r,f,z);});
}
for(let t=0;t<2;t++)for(const lens of profiles){
 const r=lens.reduce((a,b)=>a+b,0), hubs=lens.map((l,j)=>sum(lens.slice(0,j),x=>x));
 const ring=Array.from({length:r},(_,i)=>i);
 const S=U.map(()=>U.map(()=>0));for(const x of U)for(const y of U)if(x>y)S[x][y]=S[y][x]=(!t||rnd()%5!==0)?1:0;
 const W=()=>S.map(R=>R.map(z=>z?((rnd()>>>9)%5)-2:0));
 const edge=ring.map(W), spoke=hubs.map(W), un=ring.map(()=>U.map(()=>((rnd()>>>9)%5)-2)), apex=U.map(()=>((rnd()>>>9)%5)-2);
 for(let mask=0;mask<2**r;mask++) for(const lowApex of [true,false]){
  const D=ring.map(i=>mask>>i&1?[3]:[0,1,2]);
  const da=lowApex?[0,1]:[2,3];
  const literal=sum(da,a=>apex[a]*go(D,ring,x=>prod(ring,i=>edge[i][x[i]][x[(i+1)%r]]*un[i][x[i]])*prod(hubs,(i)=>spoke[hubs.indexOf(i)][a][x[i]])));
  if(lowApex){
   const T=hubs.map((j,l)=>{
    const end=j+lens[l];let A=edge[j];
    for(let i=j+1;i<end;i++)A=M(A,U.map(x=>U.map(y=>D[i].includes(x)?un[i][x]*edge[i][x][y]:0)));
    return A;
   });
   // Wanted coordinates from structurally distinct hub-neighbor assignments; virtual diagonal allowed.
   const dict=T.map((A,l)=>{
    const result=new Map();for(const a of da)for(const x of U)for(const y of U)if(S[a][x]&&S[a][y])result.set(x*N+y,A[x][y]);
    return result;
   });
   const actual=sum(da,a=>{
    const dom=D.map((A,i)=>hubs.includes(i)?A.filter(v=>S[a][v]):A);
    return apex[a]*go(dom,hubs,x=>prod(hubs,j=>{
     const l=hubs.indexOf(j),next=hubs[(l+1)%hubs.length];
     return spoke[l][a][x[j]]*un[j][x[j]]*dict[l].get(x[j]*N+x[next]);
    }));
   });
   check("apex-low-fold",actual,literal);
  }else{
   const actual=sum(da,a=>{
    const d=D.map((A,i)=>hubs.includes(i)?A.filter(v=>S[a][v]):A), unary=(i,x)=>un[i][x]*(hubs.includes(i)?spoke[hubs.indexOf(i)][a][x]:1);
    if(mask){
     const s=ring.find(i=>mask>>i&1);
     return apex[a]*sum(d[s],z=>{
      let row=U.map(x=>x===z?unary(s,x):0);
      for(let t=0;t<r-1;t++){const j=(s+t)%r,k=(j+1)%r;row=U.map(y=>d[k].includes(y)?unary(k,y)*sum(U,x=>row[x]*edge[j][x][y]):0);}
      return sum(U,x=>row[x]*edge[(s+r-1)%r][x][z]);
     });
    }else{
     const m=Math.floor(r/2), one=ring.slice(0,m+1),two=ring.slice(m).concat([0]);
     const make=(path,first)=>{
      const map=new Map();
      go(d,path,x=>{
       const key=x[0]*N+x[m];
       const w=prod(path.slice(0,-1),i=>edge[i][x[i]][x[(i+1)%r]])*prod(path.filter(i=>first||i!==0&&i!==m),i=>unary(i,x[i]));
       map.set(key,(map.get(key)??0)+w);return 0;
      });return map;
     };
     const A=make(one,true),B=make(two,false);
     return apex[a]*sum([...A.keys()],k=>A.get(k)*(B.get(k)??0));
    }
   });
   check(mask?"apex-high-layer":"apex-high-meet",actual,literal);
  }
 }
}
if(logs["apex-low-fold"]!==1792||logs["apex-high-layer"]!==1784||logs["apex-high-meet"]!==8||!nonzero["apex-high-meet"])throw Error(JSON.stringify({logs,nonzero}));
if(36*2-1!==71||36*7/4+8!==71||36+5*7!==71)throw Error("rational rates");
console.log({logs,nonzero});
