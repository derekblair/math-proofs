/* Exact eight-port uniqueness contradiction: independent enumeration and elimination. */
const all=[0,1,2,3,4,5,6,7,8,9,10,11],groups=[[0,1,2],[3,4],[5,6],[7,8],[9,10,11]];
function* match(v){
 if(v.length===0){yield [];return;}
 const [a,...r]=v;for(let i=0;i<r.length;i++)for(const t of match(r.filter((_,j)=>i!==j)))yield [[a,r[i]],...t];
}
function* subset(a,k,i=0,p=[]){
 if(!k){yield p;return;}if(a.length-i<k)return;
 for(let j=i;j+k<=a.length;j++)yield* subset(a,k-1,j+1,[...p,a[j]]);
}
const bit=s=>s.reduce((m,i)=>m|(1<<i),0);
const ports=p=>p.flatMap(e=>e), ms=p=>bit(ports(p));
const norm=p=>p.map(([e,f])=>e<f?e+":"+f:f+":"+e).sort().join(",");
function connects(a,b){
 if(!a.length||!b.length||ms(a)!==ms(b))return false;
 const p=ports(a),found=new Set([p[0]]);
 for(let i=0;i<p.length;i++)for(const [x,y]of [...a,...b]){if(found.has(x))found.add(y);if(found.has(y))found.add(x);}
 return found.size===p.length;
}

const outside=Array.from({length:7},()=>[]);
for(let t=0;t<4;t++){
 const cut=9|(t<<1);let first=0,S=[[]];
 for(let j=0;j<5;j++)if(j===4||!(cut>>j&1)){
  const Z=first===j?[...subset(groups[j],2)]:groups[first].flatMap(u=>groups[j].map(v=>[u,v]));
  S=S.flatMap(m=>Z.map(z=>[...m,z]));first=j+1;
 }outside[S[0].length].push(...S);
}
const plant=[[[0,9]],[[1,2],[3,5],[4,7],[6,8],[10,11]]];
const patch=[[[2,5],[6,9]],[[2,6],[5,9]],[[2,9],[5,6]]];
const common=[[0,3],[1,4],[7,10],[8,11]],caps=[];
for(let l=0;l<3;l++)for(let r=0;r<3;r++)for(let p=0;p<3;p++){
 const rotate=v=>v<3?(v+l)%3:v>=9?9+(v-9+r)%3:v;
 caps.push({C:[...common,...patch[p]].map(z=>z.map(rotate)),len:p===2?4:6});
}
const mkey=z=>z.map(norm).join(";");
const Ccache=new Map();
function conn(a,b){
 if(!a.length)return !b.length;
 if(!b.length)return false;if(a.length===1)return ms(a)===ms(b)&&b.length===1;
 const x=norm(a)+";"+norm(b);
 if(!Ccache.has(x))Ccache.set(x,connects(a,b));return Ccache.get(x);
}
const support=[0,0,0,0];let checked=0,plantSeen=0;
for(const k of [0,2,4,6])for(const A of subset(all,k)){
 if(k===6&&!A.includes(0))continue;
 const B=all.filter(i=>!A.includes(i)),u=bit(A);
 const kept=[];
 for(const {C,len}of caps){
  const side=C.map(([x,y])=>Number((u>>x)&1));
  if(C.some(([x,y],i)=>side[i]!==((u>>y)&1)))continue;
  const vote=side.slice(1,len).reduce((s,c)=>s^(c===side[0]),0);
  if(vote)kept.push([C.filter((_,i)=>side[i]),C.filter((_,i)=>!side[i])]);
 }
 for(const a of match(A))for(const b of match(B)){
  checked++;let p=0;
  for(const [v,w]of kept)if(conn(a,v)&&conn(b,w))p^=1;
  if(p){
   if(![a,b].some(z=>z.length&&outside[z.length].some(o=>conn(z,o))))throw Error("not protected-spliceable");
   support[k/2]++;
  }
  if(mkey([a,b])===mkey(plant)){if(p!==1)throw Error("plant parity");plantSeen++;}
 }
}
if(checked!==332640||support.join()!=="0,3456,6912,2304"||plantSeen!==1)throw Error("coverage");
console.log(JSON.stringify({states:checked,support,protectedOutside:outside.map(x=>x.length),plantSeen,capings:caps.length}));
