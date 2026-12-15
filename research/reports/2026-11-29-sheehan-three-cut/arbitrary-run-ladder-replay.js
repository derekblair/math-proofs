
const R=n=>[...Array(n).keys()],n=15,k=8,L=4,X=R(n),V=R(n+k*L);
const T=R(k).map(i=>R(L).map(j=>n+i*L+j));
const E=(u,v)=>u<v?[u,v]:[v,u],key=e=>e.join(","),ring=P=>P.map((v,i)=>E(v,P[(i+1)%P.length]));
const F=[[0,3,6,9,12],[1,4,7,10,13],[2,5,8,11,14],[41,46,35,32,34,29,43,40,42,37,19,16,18,44,15,33,38,36,39,31,28,30,25,17,22,20,23,45,27,24,26,21]];
const H=X.flatMap(i=>i<k?[i,...T[i]]:[i]), Ge=ring(H).concat(...F.map(ring)), Gk=new Set(Ge.map(key));
const adj=(E,v)=>E.filter(e=>e.includes(v)).map(e=>e.find(u=>u!==v));
const A=V.map(v=>adj(Ge,v));
if(Gk.size!==2*V.length||A.some(e=>e.length!==4))throw Error("not simple quartic");
let four=0;
for(let a of V)for(let b of V)for(let c of V)if(a<b&&b<c){
 let z=new Set([V.find(x=>x!==a&&x!==b&&x!==c)]);
 for(let v of z)for(let w of A[v])if(w!==a&&w!==b&&w!==c)z.add(w);
 if(z.size!==V.length-3)throw Error("cut of size 3");four++;
}
const need=R(k-1).flatMap(j=>[E(T[j][1],T[j+1][0]),E(T[j+1][3],T[j][2]),E(T[j][3],T[j][1])]);
const Bk=new Set(ring(F[3]).map(key));if(!need.every(e=>Bk.has(key(e))))throw Error("ladder geometry");
const ra=X.map(v=>adj(ring(X).concat(...F.slice(0,3).map(ring)),v));
let stats={n:0,omittedMax:0,multipleBlocks:0,maxLength:0}, witness;
function lift(P){
 let kset=new Set(ring(P).map(key)), gone=R(k).filter(j=>!kset.has(key(E(j,j+1))));
 let mblock=gone.filter(j=>!gone.includes(j-1));
 stats.n++;stats.multipleBlocks+=Number(mblock.length>=2);stats.omittedMax=Math.max(stats.omittedMax,gone.length);
 let J=P.flatMap((x,z)=>{
  let y=P[(z+1)%n], j=Math.min(x,y);if(Math.abs(x-y)!==1||j>=k)return [x];
  let a=T[j].slice();
  if(gone.includes(j+1)){
   let t=j+1;while(gone.includes(t+1))t++;stats.maxLength=Math.max(stats.maxLength,t-j);
   let Q=[];for(let c=j+1;c<=t;c++)Q.push(...T[c].slice(0,2));
   for(let c=t;c>=j;c--)Q.push(...T[c].slice(2));
   Q.push(...T[j].slice(0,2).reverse());a=Q.reverse();
  }
  if(x>y)a.reverse();return [x,...a];
 });
 if(J.length!==V.length||new Set(J).size!==V.length||!ring(J).every(e=>Gk.has(key(e))))throw Error("invalid lift");
 if(P.join()!==X.join()&&new Set(ring(J).map(key)).size!==V.length)throw Error("not a Hamilton cycle");
 if(gone.join()==="2,4,5,6,7")witness={P,J};
}
function dfs(P){if(P.length===n){if(ra[P.at(-1)].includes(0))lift(P);return;}
 for(let v of ra[P.at(-1)])if(!P.includes(v))dfs(P.concat(v));
}
dfs([0,1]);if(!witness||stats.multipleBlocks===0||stats.maxLength<4)throw Error("missing stress");
console.log({four,stats,witness});
