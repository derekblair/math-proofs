let seed=918273;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const norm=p=>{if(p[2]<0n)p=p.map(x=>-x);let g=gcd(gcd(p[0],p[1]),p[2]);return p.map(x=>x/g)};
const e=(h,p)=>h.reduce((s,a,i)=>s+a*p[i],0n);
const orient=(p,q,r)=>p[0]*(q[1]*r[2]-q[2]*r[1])-p[1]*(q[0]*r[2]-q[2]*r[0])+p[2]*(q[0]*r[1]-q[1]*r[0]);
const eq=(p,q)=>p.every((v,i)=>v===q[i]);
function clip(poly,h){
 let out=[];for(let i=0;i<poly.length;i++){const p=poly[i],q=poly[(i+1)%poly.length],a=e(h,p),b=e(h,q);if(a>=0n)out.push(p);if(a*b<0n)out.push(norm(p.map((v,j)=>b*v-a*q[j])));}
 out=out.filter((p,i)=>!i||!eq(p,out[i-1]));if(out.length>1&&eq(out[0],out.at(-1)))out.pop();
 return out.length>=3&&out.slice(1,-1).some((p,i)=>orient(out[0],p,out[i+2])!==0n)?out:[];
}
let cases=0,vertices=0,leaves=0,queries=0,conflicts=0,nodes=0,rejects=0,profileCount=0,rangeCount=0,picks=0;
for(let run=0;run<72;run++){const shrink=2+run%5;
 const H=Array.from({length:14},()=>{let a=BigInt(rnd(11)-5),b=BigInt(rnd(11)-5);if(!a&&!b)a=1n;return [a,b,BigInt(rnd(29)-14)];});
 const box=[[-10n,-10n,1n],[10n,-10n,1n],[10n,10n,1n],[-10n,10n,1n]];
 const payload=s=>s.reduce((v,x,i)=>v+(x?((i*13+17)%11):0),0)%17;
 function build(ids,known){
  nodes++;if(!ids.length)return {v:payload(known)};
  let ts; const full=[{poly:box,bits:""}]; let profiles=full;
 for(let id of ids)profiles=profiles.flatMap(c=>[0,1].map(b=>({poly:clip(c.poly,H[id].map(x=>b?x:-x)),bits:c.bits+b})).filter(c=>c.poly.length));
 let ranges=new Set();
 for(let a=0;a<profiles.length;a++)for(let b=a+1;b<profiles.length;b++){let mask=0;for(let j=0;j<ids.length;j++)if(profiles[a].bits[j]!==profiles[b].bits[j])mask|=1<<j;let t=0,z=mask;while(z){z&=z-1;t++;}if(t*3*shrink>ids.length)ranges.add(mask);}
 profileCount+=profiles.length;rangeCount+=ranges.size;let sample=[];while(ranges.size){let best=-1,score=-1;for(let j=0;j<ids.length;j++){let t=0;for(let m of ranges)if(m&(1<<j))t++;if(t>score){score=t;best=j;}}if(score<=0)throw Error("unhit");sample.push(ids[best]);picks++;for(let m of ranges)if(m&(1<<best))ranges.delete(m);}
 let cells=[{poly:box,bits:""}];for(let id of sample){cells=cells.flatMap(c=>[0,1].map(b=>({poly:clip(c.poly,H[id].map(x=>b?x:-x)),bits:c.bits+b})).filter(c=>c.poly.length));}
   ts=[];for(let c of cells){vertices+=c.poly.length;for(let i=1;i+1<c.poly.length;i++){let tri=[c.poly[0],c.poly[i],c.poly[i+1]];if(orient(...tri)===0n)continue;let next=known.slice(),rem=[];
    for(let id of ids){let vals=tri.map(p=>e(H[id],p));if(vals.some(v=>v>0n)&&vals.some(v=>v<0n))rem.push(id);else{if(vals.every(v=>v===0n))throw Error("flat");next[id]=vals.some(v=>v>0n);}}
    conflicts+=rem.length;ts.push({tri,bits:c.bits,rem,next});
   }}
   if(!ts.every(t=>shrink*t.rem.length<=ids.length))throw Error('cut');leaves+=ts.length;return{sample,ts:ts.map(t=>({...t,child:build(t.rem,t.next)}))};
 }
 const tree=build(H.map((_,i)=>i),[]);
 function lookup(t,p){if("v"in t)return t.v;let bits=t.sample.map(i=>+(e(H[i],p)>0n)).join("");let found=t.ts.find(x=>x.bits===bits&&x.tri.every((v,i)=>orient(v,x.tri[(i+1)%3],p)>=0n));if(!found)throw Error("missing simplex");return lookup(found.child,p);}
 for(let x=-9;x<=9;x++)for(let y=-9;y<=9;y++){let p=[BigInt(x),BigInt(y),1n],s=H.map(h=>e(h,p));if(s.some(v=>v===0n))continue;if(lookup(tree,p)!==payload(s.map(v=>v>0n)))throw Error("payload");queries++;}
 cases++;
}
console.log(JSON.stringify({cases,vertices,leaves,queries,conflicts,nodes,rejects,profileCount,rangeCount,picks}));