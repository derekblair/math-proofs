// Global parity features of cubic vertex replacement patterns.
const assert=(x,m)=>{if(!x)throw Error(m)};
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],match=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]],opp=[0,1,2,2,1,0];
const MARK=[620];
const U=Array.from({length:9},(_,i)=>i<6?[0,1,2].filter(x=>x!==opp[i]):[i-6]);
function host(n,F){
 const E=Array.from({length:n},(_,i)=>[i,(i+1)%n]);for(const c of F)for(let i=0;i<c.length;i++)E.push([c[i],c[(i+1)%c.length]]);
 const inc=Array.from({length:n},()=>[]);E.forEach(([u,v],i)=>{inc[u].push(i);inc[v].push(i)});
 assert(inc.every(a=>a.length===4),'4 regular');assert(new Set(E.map(([u,v])=>[u,v].sort((a,b)=>a-b).join(','))).size===E.length,'simple');
 const pow=3**n,pm=3**(n-1),dim=E.length*pow+n*pm;
 function choices(t,skip=-1){
  let s=[0],b=1;for(let i=0;i<n;i++){if(i===skip)continue;let q=[];for(let z of s)for(let x of U[t[i]])q.push(z+x*b);s=q;b*=3;}return s;
 }
 function feat(mask,t,marked=true){
   let y=0n;const x=choices(t);for(let j=0;j<E.length;j++)if(mask>>j&1)for(let z of x)y|=1n<<BigInt(j*pow+z);
   if(marked)for(let v=0;v<n;v++){const xs=choices(t,v);for(let m=0;m<1;m++)if(MARK[m]>>t[v]&1)for(let z of xs)y|=1n<<BigInt(E.length*pow+(v+m)*pm+z);}
   return y;
 }
 function enumerate(callback){
  const deg=new Uint8Array(n),r=new Int8Array(2*n),local=new Int8Array(n);
  for(let mask=0;mask<2**(2*n);mask++){
   deg.fill(0);for(let j=0;j<2*n;j++)if(mask>>j&1){deg[E[j][0]]++;deg[E[j][1]]++;}
   if(deg.some(x=>x!==2&&x!==4))continue;
   let doubles=0;
   for(let i=0;i<n;i++){if(deg[i]===4){doubles++;local[i]=6;}else{let p=[];for(let j=0;j<4;j++)if(mask>>inc[i][j]&1)p.push(j);local[i]=pairs.findIndex(([a,b])=>a===p[0]&&b===p[1]);}}
   function rec(v){
    if(v<n){if(deg[v]===2)rec(v+1);else for(let j=6;j<9;j++){local[v]=j;rec(v+1);}return;}
    for(let i=0;i<2*n;i++)r[i]=i;
    const root=i=>{while(r[i]!==i)i=r[i];return i};
    for(let i=0;i<n;i++){const t=local[i],pr=t<6?[pairs[t]]:match[t-6];for(const [a,b] of pr)r[root(inc[i][a])]=root(inc[i][b]);}
    let rt=-1;for(let j=0;j<2*n;j++)if(mask>>j&1){let v=root(j);if(rt<0)rt=v;else if(rt!==v)return;}
    callback(mask,Array.from(local),doubles);
   }
   rec(0);
  }
 }
 // Exact highest-set-bit Gaussian elimination over F2.
 const pivot=x=>x.toString(2).length-1;
 const bases=[new Map,new Map],stats={connected:0,double:0,single:0,allParityZero:false,dimension:dim};
 function reduce(x,b,add){while(x){let p=pivot(x);if(!b.has(p)){if(add)b.set(p,x);return x;}x^=b.get(p);}return 0n}
 let total=0n,plant=0n,plantE=0n;
 enumerate((m,t,d)=>{
   stats.connected++;let y=feat(m,t),ye=y&((1n<<BigInt(E.length*pow))-1n);total^=y;
   if(!d){stats.single++;if(m===2**n-1){assert(plant===0n,'unique planted pattern');plant=y;plantE=ye;}}
   else{stats.double++;reduce(y,bases[1],true);reduce(ye,bases[0],true);}
 });
 assert(total===0n&&plant!==0n,'global Smith');stats.allParityZero=true;
 stats.ranks=bases.map(x=>x.size);stats.provesAlternate=[reduce(plantE,bases[0],false)!==0n,reduce(plant,bases[1],false)!==0n];
 return stats;
}
const cases=[[8,[[0,2,4],[1,5,7,3,6]]],[8,[[0,2,4,6],[1,3,5,7]]],[5,[[0,2,4,1,3]]],[6,[[0,2,4],[1,3,5]]],[7,[[0,2,4,6,1,3,5]]],[7,[[0,2,4],[1,3,6,5]]]];
for(const [n,F] of cases){if(F.some(c=>c.some((v,i)=>[1,n-1].includes(Math.abs(v-c[(i+1)%c.length])))))continue;console.log(JSON.stringify({n,F,...host(n,F)}));}