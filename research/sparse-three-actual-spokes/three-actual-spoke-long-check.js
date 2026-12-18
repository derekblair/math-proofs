const U=[0,1,2,3],N=U.length;let seed=659;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const sum=(a,f)=>a.reduce((s,x)=>s+f(x),0),prod=(a,f)=>a.reduce((s,x)=>s*f(x),1),tr=A=>U.map(i=>U.map(j=>A[j][i]));
function go(V,D,f,x=[]){if(!V.length)return f(x);const [a,...r]=V;return sum(D[a],i=>{const z=x.slice();z[a]=i;return go(r,D,f,z);});}
const hist={},nz={};let diagonals=0;
function chk(name,a,b){if(a!==b)throw Error([name,a,b]);hist[name]=(hist[name]??0)+1;if(a)nz[name]=(nz[name]??0)+1;}
const key=(x,y)=>x*N+y;
function flow(chain,init){let r=init;for(const M of chain)r=U.map(y=>sum(U,x=>r[x]*M[x][y]));return r;}
function sel(chain,support,Q,t){
 const R=new Map(),low=[];
 for(const k of Q){const x=Math.floor(k/N),y=k%N;
  if(chain.length===1)R.set(k,chain[0][x][y]);
  else if(support[x].length>t)R.set(k,flow(chain,U.map(i=>+(i===x)))[y]);
  else if(support[y].length>t)R.set(k,flow(chain.slice().reverse().map(tr),U.map(i=>+(i===y)))[x]);
  else if(chain.length===2)R.set(k,sum(support[x],j=>chain[0][x][j]*chain[1][j][y]));
  else low.push(k);
 }
 if(low.length){
 const I=new Set();for(const k of low)for(const a of support[Math.floor(k/N)])for(const b of support[k%N])I.add(key(a,b));
 const H=sel(chain.slice(1,-1),support,I,t);
 for(const k of low){const x=Math.floor(k/N),y=k%N;
 R.set(k,sum(support[x],a=>sum(support[y],b=>chain[0][x][a]*H.get(key(a,b))*chain.at(-1)[b][y])));
 }}
 return R;
}
for(const len of [4,5,6])for(const diag of [0,1])for(let t=0;t<4;t++){
 const V=Array.from({length:len+4},(_,j)=>j), path=[0,...V.slice(5),4];
 const es=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,4],[3,4],...path.slice(1).map((y,i)=>[path[i],y])];if(diag)es.push([2,3]);
 const S=U.map(()=>U.map(()=>0));for(const x of U)for(const y of U)if(x>y)S[x][y]=S[y][x]=t<3||rnd()%6!==0?1:0;
 const NB=S.map(row=>U.filter(i=>row[i])),W=V.map(()=>[]),u=V.map(()=>U.map(()=>((rnd()>>>11)%5)-2));
 for(const [a,b]of es){W[a][b]=S.map(R=>R.map(z=>z?((rnd()>>>11)%5)-2:0));W[b][a]=tr(W[a][b]);}
 const A=[0,2], D=V.map(i=>i===0?A:U);
 const literal=go(V,D,x=>prod(es,([a,b])=>W[a][b][x[a]][x[b]])*prod(V,i=>u[i][x[i]]));
 const req=new Map();
 for(const z of A)for(const b of NB[z])for(const x of NB[z])for(const y of NB[z])for(const p of NB[z]){
  const w=u[0][z]*u[1][b]*u[2][x]*u[3][y]*u[path[1]][p]*W[0][1][z][b]*W[0][2][z][x]*W[0][3][z][y]*W[0][path[1]][z][p]*W[1][2][b][x]*W[1][3][b][y]*(diag?W[2][3][x][y]:1);
  const k=key(x,y)*N+p;req.set(k,(req.get(k)??0)+w);if(x===y)diagonals++;
 }
 const suffix=path.slice(1).reverse();
 // suffix starts at c=4 and ends at p; put all true interior unaries on same row once.
 const chain=suffix.slice(1).map((b,i)=>U.map(x=>U.map(y=>W[suffix[i]][b][x][y]*(i+2<suffix.length?u[b][y]:1))));
 const weight=(x,y,c)=>u[4][c]*W[2][4][x][c]*W[3][4][y][c];
 for(const [capWitness,capRow] of [[0,N],[N,0],[N,N],[2,2]]){
  const high=U.filter(c=>NB[c].length>capWitness),low=U.filter(c=>!high.includes(c)), H=new Map(high.map(c=>[c,flow(chain,U.map(i=>+(i===c)))]));
  const rows=new Map();for(const c of low)for(const x of NB[c])for(const y of NB[c]){
   const k=key(x,y);if(!rows.has(k))rows.set(k,[]);rows.get(k).push([c,weight(x,y,c)]);
  }
  const Q=new Set(), full=new Map();
  for(const rq of req.keys()){
   const k=Math.floor(rq/N),p=rq%N,R=rows.get(k)??[];
   if(R.length>capRow){if(!full.has(k)){const z=Object.fromEntries(R);full.set(k,flow(chain,U.map(x=>z[x]??0)));}}
   else for(const [c] of R)Q.add(key(c,p));
  }
  const S1=sel(chain,NB,Q,capWitness);
  const grouped=sum([...req.entries()],([rq,w])=>{
   const k=Math.floor(rq/N),p=rq%N,x=Math.floor(k/N),y=k%N;
   return w*(sum(high,c=>weight(x,y,c)*H.get(c)[p])+
   (full.has(k)?full.get(k)[p]:sum(rows.get(k)??[],([c,z])=>z*S1.get(key(c,p)))));
  });
  chk("L"+len+"d"+diag,grouped,literal);
 }
}
if(Object.values(hist).reduce((a,b)=>a+b,0)!==96||Object.keys(nz).length!==6||!diagonals)throw Error(JSON.stringify({hist,nz,diagonals}));
console.log({hist,nz,diagonals});