// Run with Node.js. The exterior edge has an unconstrained side. Find its abstract parity dependency.

function find(n,groups,bluePlant) {
const full=(1<<n)-1;
const m=Array.from({length:full+1},()=>[]);
m[0]=[[]];
const bit=i=>31-Math.clz32(i&-i);
for(let mask=1;mask<=full;mask++){
 const u=bit(mask),s=mask^(1<<u);
 for(let j=s;j;j&=j-1)for(const tail of m[s^(j&-j)])m[mask].push([n*u+bit(j),...tail]);
}
function connected(a,b){if(a.length<2)return true;
 const f=[],g=[];
 for(const e of a){const u=e/n|0,v=e%n;f[u]=v;f[v]=u}
 for(const e of b){const u=e/n|0,v=e%n;g[u]=v;g[v]=u}
 const s=a[0]/n|0;let u=s,k=0;
 do{u=g[f[u]];k++}while(u!==s);
 return k===a.length;
}
const cm=m.map(arr=>arr.map(a=>arr.filter(b=>connected(a,b))));
const w=n/2+1;
const ci=new Map(m[full].map((a,i)=>[a.join(","),i]));
const cover=Array.from({length:full+1},()=>[]);
for(let mask=0;mask<=full;mask++)for(let t=0;t<1<<(groups.length-1);t++){
 const used=Array.from({length:groups.length-1},(_,i)=>t>>i&1);
 const ports=groups.map(g=>g.filter(i=>mask>>i&1));
 if(ports.some((g,i)=>g.length+(used[i-1]??0)+(used[i]??0)!==2))continue;
 let row=[],run=[];
 for(let i=0;i<groups.length;i++){run.push(...ports[i]);if(!used[i]){row.push(n*run[0]+run[1]);run=[]}}
 cover[mask].push(row);
}
const high=x=>{const s=x.toString(16);return (s.length-1)*4+31-Math.clz32(parseInt(s[0],16))};
function sig(mask,i,j){
 let result=0n;
 for(const p of cm[mask][i])for(const q of cm[full^mask][j]){
  const c=[...p,...q].sort((a,b)=>a-b);
  let val=1;
  for(let k=0;k<c.length;k++)if(mask>>(c[k]/n|0)&1)val|=2<<k;
  result^=BigInt(val)<<BigInt(ci.get(c.join(","))*w);
 }
 return result;
}
const basis=[], forbidden=[];let rank=0,bad=0,good=0;
for(let mask=0;mask<=full;mask++)for(let i=0;i<m[mask].length;i++)for(let j=0;j<m[full^mask].length;j++){
 if(cover[mask].some(c=>connected(m[mask][i],c))){good++;continue}
 const id=bad++;forbidden.push([mask,i,j]);
 let x=sig(mask,i,j), combo=1n<<BigInt(id);
 while(x){
  const k=high(x);
  if(basis[k]===undefined){basis[k]=[x,combo];rank++;break}
  x^=basis[k][0];combo^=basis[k][1];
 }
}
const plantMask=(1<<0)|(1<<(n-1));
const pidx=m[full^plantMask].findIndex(a=>a.join(",")===bluePlant.map(([a,b])=>a*n+b).join(","));
if(pidx<0)throw Error("bad plant");
const plant=sig(plantMask,0,pidx);
let x=plant, combo=0n;
 while(x && basis[high(x)]){const [row, proof]=basis[high(x)];x^=row;combo^=proof;}
 if(x)throw Error('not a barrier');
 const certificate=forbidden.filter((_,i)=>combo>>BigInt(i)&1n);
 if(certificate.reduce((r,s)=>r^sig(...s),plant))throw Error('incorrect XOR');
 return {n,bad,good,rank,certificate};
}
console.log(JSON.stringify(find(8,[[0,1,2],[3,4],[5,6,7]],[[1,2],[3,4],[5,6]])));
