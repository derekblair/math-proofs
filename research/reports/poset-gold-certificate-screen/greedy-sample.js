function scan(n,random,limit){
let z=2451091481;const rnd=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return z>>>0;};
const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
const seen=new Set;let tested=0,nonchain=0,noCert=0,greedyFail=0,first=[],noOther=0;
for(let so=0;so<limit;so++){
 const a=Array(n).fill(0),mask=random?(rnd()&((1<<E.length)-1)):so;
 E.forEach(([u,v],i)=>{if(mask>>i&1)a[u]|=1<<v;});
 for(let u=n-1;u>=0;u--)for(let v=u+1;v<n;v++)if(a[u]>>v&1)a[u]|=a[v];
 const id=a.join(",");if(seen.has(id))continue;seen.add(id);
 const I=E.filter(([u,v])=>!(a[u]>>v&1));if(!I.length)continue;nonchain++;
 const prev=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(a[i]>>j&1)prev[j]|=1<<i;
 const ns=[],bits=[];
 for(let i=0;i<I.length;i++)ns[i]=0;
 function dfs(done,pos,word){
  if(word.length===n){const i=bits.length;let row=0;for(let b=0;b<I.length;b++){const [x,y]=I[b];if(pos[x]<pos[y]){ns[b]++;row|=1<<b;}}bits.push(row);return;}
  for(let i=0;i<n;i++)if(!(done>>i&1)&&(done&prev[i])===prev[i]){pos[i]=word.length;dfs(done|1<<i,pos,word.concat(i));}
 }
 dfs(0,[],[]);const L=bits.length;
 if(ns.some(v=>2*v===L))continue;
 tested++;const ps=ns.map(v=>Math.min(v,L-v)),f=ns.map(v=>+(2*v>L)),mx=Math.max(...ps);
 let good=false,best=false,pass;
 const J=Array.from({length:I.length},(_,i)=>i).sort((a,b)=>ps[b]-ps[a]);
 for(let b=0;b<J.length;b++){
  const i=J[b];for(let c=b+1;c<J.length;c++){
   const j=J[c]; if(2*ps[i]+ps[j]<L)continue;
   let overlap=0;for(const v of bits)if(((v>>i&1)^f[i])&&((v>>j&1)^f[j]))overlap++;
   if(2*ps[i]+ps[j]-overlap>=L){good=true;if(ps[i]===mx)best=true;pass={i:I[i],j:I[j],p:ps[i],q:ps[j],ov:overlap};break;}
  }
  if(best)break;
 }
 if(!good)noCert++;
 else if(!best){greedyFail++;if(first.length<4)first.push({R:E.filter(([u,v])=>a[u]>>v&1),L,mx,pass});}
}
return {n,distinct:seen.size,nonchain,tested,noCert,greedyFail,first};
}
for(const [n,r,l] of [[5,false,1024],[6,false,32768],[7,false,1<<21],[8,true,250000]]){
 const o=scan(n,r,l); if(o.noCert||o.greedyFail)throw Error(JSON.stringify(o)); console.log(o);
}