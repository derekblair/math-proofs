const U=[0,1,2,3],N=4;
const E=[[0,1],[0,2],[0,3],[1,2],[1,5],[1,6],[2,4],[3,4],[3,5],[4,6]];
const R=Array.from({length:7},(_,i)=>i),sum=(a,f)=>a.reduce((s,x)=>s+f(x),0),prod=(a,f)=>a.reduce((s,x)=>s*f(x),1);
let seed=33901;const rd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
function all(R,D,f,x=[]){if(!R.length)return f(x);let [a,...t]=R;return sum(D[a],y=>{const q=x.slice();q[a]=y;return all(t,D,f,q);});}
const logs={},nonzero={};
function verify(k,v,a){if(v!==a)throw Error([k,v,a]);logs[k]=(logs[k]??0)+1;if(v)nonzero[k]=(nonzero[k]??0)+1;}
for(let tt=0;tt<12;tt++){
 const G=U.map(()=>U.map(()=>0));for(const x of U)for(const y of U)if(x>y)G[x][y]=G[y][x]=tt<7||rd()%4!==0?1:0;
 const A=R.map(()=>[]),u=R.map(()=>U.map(()=>((rd()>>>13)%5)-2));
 for(const [i,j] of E){A[i][j]=G.map(x=>x.map(i=>i?((rd()>>>15)%5)-2:0));A[j][i]=U.map(x=>U.map(y=>A[i][j][y][x]));}
 const NB=G.map(x=>U.filter(i=>x[i]));
 for(const zdom of [[0,1],[2,3]])for(const xydom of [U,[0,1,2]]){
  const D=R.map(i=>i===1?zdom:i===0||i===2?xydom:U);
  const val=all(R,D,x=>prod(E,([i,j])=>A[i][j][x[i]][x[j]])*prod(R,i=>u[i][x[i]]));
  const pin=(z,t,c,p)=>sum(NB[z],h=>u[p][h]*A[1][p][z][h]*A[p][t][h][c]);
  const lef=(z,x,c)=>u[0][x]*u[3][c]*A[1][0][z][x]*A[0][3][x][c]*pin(z,3,c,5);
  const rig=(z,y,d)=>u[2][y]*u[4][d]*A[1][2][z][y]*A[2][4][y][d]*pin(z,4,d,6);
  const final=(x,y,c,d)=>A[0][2][x][y]*A[3][4][c][d];
  let tiny=0;
  for(const z of zdom)for(const x of NB[z].filter(x=>xydom.includes(x)))for(const y of NB[z].filter(y=>xydom.includes(y)))
  for(const p of NB[z])for(const q of NB[z]){
   const left=c=>u[3][c]*A[0][3][x][c]*A[5][3][p][c],right=d=>u[4][d]*A[2][4][y][d]*A[6][4][q][d];
   tiny+=u[1][z]*u[0][x]*u[2][y]*u[5][p]*u[6][q]*A[1][0][z][x]*A[1][2][z][y]*A[1][5][z][p]*A[1][6][z][q]*A[0][2][x][y]*sum(U,c=>sum(U,d=>left(c)*A[3][4][c][d]*right(d)));
  }
  verify("tiny",tiny,val);
  for(const k of [0,2,3,4]){
   let near=0,g=0;
   for(const z of zdom){
    const D0=NB[z].filter(x=>xydom.includes(x)), deg=c=>NB[c].filter(x=>D0.includes(x)).length;
    const Lo=U.filter(c=>deg(c)<=k),Hi=U.filter(c=>!Lo.includes(c));
    for(const [lc,ld] of [[Lo,Lo],[Lo,Hi],[Hi,Lo],[Hi,Hi]]){
     const t=sum(lc,c=>sum(ld,d=>A[3][4][c][d]*sum(D0,x=>sum(D0,y=>lef(z,x,c)*rig(z,y,d)*A[0][2][x][y]))));
     const rev=sum(D0,x=>sum(D0,y=>A[0][2][x][y]*sum(lc,c=>sum(ld,d=>lef(z,x,c)*rig(z,y,d)*A[3][4][c][d]))));
     verify("pivot-mask",t,rev);near+=u[1][z]*t;
    }
    const M=D0.flatMap(x=>NB[x].map(c=>[x,c,lef(z,x,c)]));
    const P=D0.flatMap(y=>NB[y].map(d=>[y,d,rig(z,y,d)]));
    if(Math.min(M.length,P.length)<=k)
     g+=u[1][z]*sum(M,([x,c,v])=>sum(P,([y,d,w])=>v*w*final(x,y,c,d)));
    else{
      const K=U.map(()=>U.map(()=>0)),L=U.map(()=>U.map(()=>0));
      for(const [x,c,v] of M)K[x][c]+=v;for(const [y,d,w] of P)L[y][d]+=w;
      g+=u[1][z]*sum(U,c=>sum(U,d=>A[3][4][c][d]*sum(U,x=>sum(U,y=>K[x][c]*A[0][2][x][y]*L[y][d]))));
    }
   }
   verify("restricted-four-cycle",near,val);verify("global-tuple-groups",g,val);
  }
 }
}
for(let t=0;t<30;t++){
 const B=U.map(()=>U.map(()=>((rd()>>>13)%5)-2)),C=U.map(()=>U.map(()=>((rd()>>>12)%5)-2));
 const mask=U.map(()=>U.map(()=>rd()%3!==0?((rd()>>>15)%5)-2:0));
 const dot=sum(U,a=>sum(U,b=>mask[a][b]*sum(U,i=>B[a][i]*C[i][b])));
 const cycle=sum(U,a=>sum(U,x=>sum(U,y=>sum(U,b=>B[a][x]*(x===y?1:0)*C[y][b]*mask[a][b]))));
 verify("skinny-matching-reduction",dot,cycle);
}
if(Object.keys(nonzero).length!==5)throw Error(JSON.stringify({logs,nonzero}));
console.log({logs,nonzero});