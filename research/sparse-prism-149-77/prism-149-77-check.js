const U=[0,1,2,3,4,5],N=U.length,roles=[0,1,2,3,4,5];
const edges=[[0,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,5]];
let seed=95051;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const sum=(v,f)=>v.reduce((a,x)=>a+f(x),0),prod=(v,f)=>v.reduce((a,x)=>a*f(x),1),tr=A=>U.map(i=>U.map(j=>A[j][i]));
function run(L,D,f,x=[]){if(!L.length)return f(x);
 const [a,...b]=L;return sum(D[a],u=>{let y=x.slice();y[a]=u;return run(b,D,f,y);});}
const branch={},nz={};
function verify(k,x,y){if(x!==y)throw Error(JSON.stringify([k,x,y]));branch[k]=(branch[k]??0)+1;if(x)nz[k]=(nz[k]??0)+1;}
for(let trial=0;trial<8;trial++){
 const S=U.map(()=>U.map(()=>false));for(const a of U)for(const b of U)if(b<a)S[a][b]=S[b][a]=trial<5||rng()%7!==0;
 const W=roles.map(()=>[]),q=roles.map(()=>U.map(()=>((rng()>>>12)%5)-2));
 for(const [a,b]of edges){W[a][b]=S.map(R=>R.map(v=>v?((rng()>>>12)%5)-2:0));W[b][a]=tr(W[a][b]);}
 const literal=x=>prod(roles,a=>q[a][x[a]])*prod(edges,([a,b])=>W[a][b][x[a]][x[b]]);
 for(let mask=0;mask<64;mask++){
  const D=roles.map(i=>mask>>i&1?[3,4,5]:[0,1,2]);
  const low=i=>!(mask>>i&1);
  const expected=run(roles,D,literal);
  const pair=[0,1,2].find(i=>low(i)&&low(i+3));
  const lows=roles.filter(low), A=[0,1,2],B=[3,4,5];
  if(pair!==undefined){
   const a=pair,b=a+3, R=roles.filter(i=>i!==a&&i!==b);
   const val=run([a,b],D,x=>{
    if(!S[x[a]][x[b]])return 0;
    const D1=D.slice();
    for(const j of R)D1[j]=D[j].filter(y=>S[x[j<3?a:b]][y]);
    return run(R,D1,literal,x);
   });
   verify("matched-low-low",val,expected);continue;
  }
  // For >=2 same-layer lows, put two lows on a,b; for 3 concentrated lows
  // this orientation is also used by the restricted-pivot contraction.
  if(A.filter(low).length<B.filter(low).length){A.reverse();B.reverse();for(let i=0;i<3;i++)[A[i],B[i]]=[B[i],A[i]];}
  const tri=(x,a,b,c)=>q[a][x[a]]*q[b][x[b]]*q[c][x[c]]*W[a][b][x[a]][x[b]]*W[a][c][x[a]][x[c]]*W[b][c][x[b]][x[c]];
  const [aa,bb,cc]=[...A].sort((i,j)=>Number(low(j))-Number(low(i)));
  const [xx,yy,zz]=[aa,bb,cc].map(i=>(i+3)%6);
  if(lows.length<=1){
   let T=new Map();const key=(r,s,t)=>r*N*N+s*N+t;
   run([aa,bb,cc],D,x=>{T.set(key(x[aa],x[bb],x[cc]),tri(x,aa,bb,cc));return 0;});
   for(const [i,j] of [[aa,xx],[bb,yy],[cc,zz]]){
    const R=i===aa?[aa,bb,cc]:i===bb?[xx,bb,cc]:[xx,yy,cc];
    const ix=R.indexOf(i),D2=D.slice();D2[i]=D[j];
    let Q=new Map();
    run(R,D2,x=>{
     const v=R.map(a=>x[a]);const h=v[ix];v[ix]=0;
     let z=0;for(const y of D[i]){v[ix]=y;z+=(T.get(key(...v))??0)*W[i][j][y][h];}
     Q.set(key(...R.map(a=>x[a])),z);return 0;
    });T=Q;
   }
   verify(lows.length?"one-low-mode":"all-high-mode",run([xx,yy,zz],D,x=>(T.get(key(x[xx],x[yy],x[zz]))??0)*tri(x,xx,yy,zz)),expected);
  }else if(A.filter(low).length===1&&B.filter(low).length===1){
   const h=roles.filter(i=>!low(i));
   const val=run(h,D,x=>{
    const fac=prod(h,i=>q[i][x[i]])*prod(edges.filter(e=>e.every(i=>!low(i))),([i,j])=>W[i][j][x[i]][x[j]]);
    return fac*prod(lows,i=>sum(D[i],v=>q[i][v]*prod(h.filter(j=>!!W[i][j]),j=>W[i][j][v][x[j]])));
   });
   verify("two-nonadjacent-low",val,expected);
  }else if(A.filter(low).length>=2&&(!low(cc)||low(zz))){
   // U on (c,x,y), then independently eliminate z or use its mode edge.
   for(const policy of [0,1]){
    const val=run([cc,xx,yy],D,x=>{
     const U1=run(policy?[bb,aa]:[aa,bb],D,y=>tri(y,aa,bb,cc)*W[aa][xx][y[aa]][y[xx]]*W[bb][yy][y[bb]][y[yy]],x);
     const G=sum(D[zz],w=>q[zz][w]*W[cc][zz][x[cc]][w]*W[xx][zz][x[xx]][w]*W[yy][zz][x[yy]][w]);
     return U1*G*q[xx][x[xx]]*q[yy][x[yy]]*W[xx][yy][x[xx]][x[yy]];
    });
    verify(low(zz)?"spread-three-low":"two-adjacent-low",val,expected);
   }
  }else{
   // First-triangle lows all concentrated: direct tiny grouping, or pin each possible actual low pivot.
   const val=run([aa,bb,cc],D,x=>tri(x,aa,bb,cc)*run([xx,yy,zz],D,y=>tri(y,xx,yy,zz)*W[aa][xx][y[aa]][y[xx]]*W[bb][yy][y[bb]][y[yy]]*W[cc][zz][y[cc]][y[zz]],x));
   verify("concentrated-tiny",val,expected);
   for(let rot=0;rot<3;rot++){
    const as=[aa,bb,cc],bs=[xx,yy,zz], [l,r,p]=[0,1,2].map(i=>as[(i+rot)%3]),[x,y,v]=[0,1,2].map(i=>bs[(i+rot)%3]);
    const z=run([p],D,P=>{
     const Pn=S[P[p]], X=D.slice();for(const i of [l,r,v])X[i]=D[i].filter(j=>Pn[j]);
     const H=U.map(uu=>U.map(vv=>q[x][uu]*q[y][vv]*W[x][y][uu][vv]*sum(X[v],z=>q[v][z]*W[x][v][uu][z]*W[y][v][vv][z]*W[p][v][P[p]][z])));
     return run([l,r],X,Y=>tri(Y,l,r,p)*sum(D[x],xl=>sum(D[y],yl=>W[l][x][Y[l]][xl]*H[xl][yl]*W[r][y][Y[r]][yl])),P);
    });
    verify("concentrated-pin",z,expected);
   }
  }
 }
}
const quo={};
function partitions(v,k,cb){if(v.length===6){cb(v,k);return;}for(let i=0;i<=k;i++)partitions(v.concat(i),Math.max(k,i+1),cb);}
partitions([],0,(v,n)=>{
 const ar=edges.map(([x,y])=>[v[x],v[y]].sort((a,b)=>a-b));if(ar.some(([a,b])=>a===b))return;
 const set=[...new Set(ar.map(e=>e.join()))];const dg=Array.from({length:n},(_,i)=>set.filter(s=>s.split(",").includes(String(i))).length).sort().join();
 const k=n+":"+set.length+":"+dg;quo[k]=(quo[k]??0)+1;
});
const known={"4:6:3,3,3,3":3,"3:3:2,2,2":2,"4:5:2,2,3,3":6,"5:7:2,2,3,3,4":6,"6:9:3,3,3,3,3,3":1};
if(Object.keys(quo).length!==Object.keys(known).length||Object.entries(known).some(([k,v])=>quo[k]!==v))throw Error(quo);
if(77+9*8!==149||77+2*45-18!==149||77+4*18!==149|| (77+3*45*17/32)>=149|| (25*45/8)>=149)throw Error("rational budget");
console.log({branch,nz,quo,checked:Object.values(branch).reduce((s,x)=>s+x,0)});

let iq=0,iqnz=0;
for(let i=0;i<8;i++){
 const D=roles.map(()=>U), W=edges.map(()=>U.map(a=>U.map(b=>a===b?0:((rng()>>>12)%5)-2))),v=roles.map(()=>U.map(()=>((rng()>>>12)%5)-2));
 const eval1=x=>prod(edges,([a,b])=>W[edges.findIndex(([i,j])=>i===a&&j===b)][x[a]][x[b]])*prod(roles,j=>v[j][x[j]]);
 const brute=run(roles,D,x=>new Set(x).size===6?eval1(x):0);
 let Q=0;
 partitions([],0,(p,n)=>{
  if(edges.some(([a,b])=>p[a]===p[b]))return;
  const sz=Array.from({length:n},(_,i)=>p.filter(j=>i===j).length);
  if(sz.some(a=>a>2))throw Error("unexpected quotient block");
  const names=Array.from({length:n},(_,i)=>i);
  Q+=(-1)**(6-n)*run(names,names.map(()=>U),x=>eval1(p.map(j=>x[j])));
 });
 if(Q!==brute)throw Error([Q,brute]);iq++;if(Q)iqnz++;
}
if(!iqnz||Object.keys(nz).length!==8)throw Error("signed zero coverage");
console.log({signedInjective:iq,nonzeroInjective:iqnz});
