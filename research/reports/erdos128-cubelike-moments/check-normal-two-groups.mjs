const test=(b)=>{if(!b)throw Error("identity failed")};
const d=(x,y)=>(((x&3)+((x&4)?-(y&3):y&3)+4)&3)|((x^y)&4);
const ch=(j,x)=>j<4?((-1)**(((j&1)*(x&1))+((j>>1)*(x>>2)))):([2,0,-2,0,0,0,0,0][x]);
const flat=(j,x)=>j<4?ch(j,x):[1,1,-1,-1,1,1,-1,-1][x];
const cos=[1,0,-1,0], sp=[1,1,-1,-1];let ans=[];
for(const mode of [0,1]){
const N=mode?64:32,dim=mode?5:4;
const T=Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>d(x%8,y%8)+8*(mode?d(x>>3,y>>3):((x>>3)+(y>>3))%4)));
const inv=T.map(row=>row.indexOf(0));
const orbs=[],done=new Set([0]);for(let x=1;x<N;x++)if(!done.has(x)){
 const orb=[...new Set(T.map((row,g)=>T[row[x]][inv[g]]).flatMap(y=>[y,inv[y]]))];
 orb.forEach(y=>done.add(y));orbs.push(orb);
}
const data=[];for(let j=0;j<5;j++)for(let k=0;k<dim;k++){
 const den=(j===4?2:1)*(mode&&k===4?2:1);
 const weights=Array.from({length:N},(_,x)=>ch(j,x%8)*(mode?ch(k,x>>3):cos[(k*(x>>3))%4]));
 const f=Array.from({length:N},(_,x)=>flat(j,x%8)*(mode?flat(k,x>>3):sp[k*(x>>3)%4]));
 data.push({j,k,den,weights,f});
}
let seed=2138192, rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
let tf=0,checks=0,witness=null;let lim=mode?12000:2**orbs.length;
for(let i=1;i<lim;i++){
 const S=[];for(let j=0;j<orbs.length;j++)if(mode?((rand()>>>26)<10):!!(i&(1<<j))) S.push(...orbs[j]);
 if(!S.length)continue;const set=new Uint8Array(N);for(const x of S)set[x]=1;
 if(S.some(x=>S.some(y=>set[T[x][y]])))continue;
 tf++;let best=0,linear=0,w;
 for(const {j,k,den,weights,f} of data){
  let t=0;for(const x of S)t+=weights[x];
  test(t%den===0);let lam=t/den;
  if(j<4&&(!mode||k<4))linear=Math.min(linear,lam);
  if(lam<best){best=lam;w=[j,k]}
  if(!j&&!k)continue;
  test(f.reduce((a,b)=>a+b,0)===0);
  let e2=0;for(let x=0;x<N;x++){let v=0;for(const y of S){const a=f[T[x][y]];v+=a;if(f[x]===1&&a===1)e2++}test(v===lam*f[x]);}
  test(4*e2===N*(S.length+lam));checks++;
 }
 test(w&&25*(S.length+best)<=4*N);
 if(best<linear&&best>-S.length&&!witness){
 const seen=new Set([0]),queue=[0];for(const x of queue)for(const y of S){
   const z=T[x][y];if(!seen.has(z)){seen.add(z);queue.push(z);}
 }
 if(queue.length===N)witness={S,best,linear,w};
}
}
ans.push({mode,N,orbits:orbs.length,tf,checks,witness});
}

// Exhaust inverse/conjugacy/odd-power closed sets in larger dihedral groups.
// m is the rotation subgroup order; the full group has size 2m.
for(const m of [8,16,32,64]){
 const N=2*m, mul=(x,y)=>((x%m+(x<m?1:-1)*(y%m)+m)%m)+((x^y)&m);
 const T=Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>mul(x,y)));
 const orbs=[];
 for(let a=1;a<m;a*=2)orbs.push(Array.from({length:m/(2*a)},(_,j)=>(2*j+1)*a));
 for(let p=0;p<2;p++)orbs.push(Array.from({length:m/2},(_,j)=>m+2*j+p));
 let tf=0,checks=0;
 for(let i=1;i<(1<<orbs.length);i++){
  const S=orbs.filter((_,j)=>i&(1<<j)).flat(), mark=new Set(S);
  if(S.some(x=>S.some(y=>mark.has(T[x][y]))))continue;
  tf++;let best=0;
  for(let j=0;j<4+m/2-1;j++){
   const f=x=>{
    if(j<4)return (-1)**((j&1)*(x&1)+(j>>1)*(x>=m));
    const a=((j-3)*(x%m)*(x<m?1:-1))%m;
    return ((a+m)%m)<m/2?1:-1;
   };
   if(j===0)continue;
   const F=Array.from({length:N},(_,x)=>f(x));
   const l=S.reduce((z,x)=>z+F[x],0);
   if(j>=4){
    // Since all odd powers are present together, any non-real
    // rotation phases cancel in real-part pairs under +m/2.
    const traceHalf=S.filter(x=>x<m).reduce((z,x)=>{
     const a=((j-3)*x)%m;
     return z+(a===0?1:a===m/2?-1:0);
    },0);
    test(l===traceHalf);
   }
   test(F.reduce((a,b)=>a+b,0)===0);
   let e2=0;
   for(let x=0;x<N;x++){
    let v=0;for(const y of S){const a=F[T[x][y]];v+=a;if(F[x]===1&&a===1)e2++}
    test(v===l*F[x]);
   }
   test(4*e2===N*(S.length+l));checks++;best=Math.min(best,l);
  }
  test(25*(S.length+best)<=4*N);
 }
 ans.push({family:"dihedral",N,orbits:orbs.length,tf,checks});
}
console.log(JSON.stringify(ans,null,2));