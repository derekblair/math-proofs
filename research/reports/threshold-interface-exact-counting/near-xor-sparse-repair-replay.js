/* Exact replay of sparse near-period repair for signed threshold scores. */
const pop=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
const sum=(a,b)=>a+b;
const weights=(w,k)=>Array.from({length:1<<k},(_,mask)=>w.reduce((v,x,i)=>v+((mask>>i&1)?x:0),0));
const gval=(g,x)=>g.w.reduce((a,v,i)=>a+((x>>i&1)?v:0),0)>=g.b?g.c:0n;
function tr(g,v){return {w:g.w.map((x,i)=>v>>i&1?-x:x),b:g.w.reduce((a,x,i)=>a-(v>>i&1?x:0),g.b),c:g.c}}
function lb(a,x){let l=0,r=a.length;while(l<r){const m=(l+r)>>1;if(a[m]<x)l=m+1;else r=m}return l}
function joint(a,b,k,character=0){const A=weights(a.w.slice(0,k),k), B=weights(b.w.slice(0,k),k);
 const t=a.w.length-k,C=weights(a.w.slice(k),t),D=weights(b.w.slice(k),t);
 const yy=[...new Set(B)].sort((x,y)=>x-y),F=Array(yy.length+1).fill(0);
 const pts=A.map((x,i)=>[x,B[i],pop(i&character)?-1:1]).sort((p,q)=>q[0]-p[0]);
 const qs=C.map((x,i)=>[a.b-x,b.b-D[i],pop(i&(character>>k))?-1:1]).sort((p,q)=>q[0]-p[0]);
 let used=0,total=0,out=0;
 for(const [x,y,w] of qs){while(used<pts.length&&pts[used][0]>=x){
  const [_,b,sgn]=pts[used++];total+=sgn;for(let u=lb(yy,b)+1;u<F.length;u+=u&-u)F[u]+=sgn;
 }let p=0;for(let u=lb(yy,y);u;u-=u&-u)p+=F[u];out+=w*(total-p);}
 return BigInt(out);
}
const norm=(g,x,k)=>({w:g.w.slice(k),b:g.w.slice(0,k).reduce((v,a,i)=>v-((x>>i&1)?a:0),g.b),c:g.c});
const energy=(gs,vs,x,k,n)=>{
 const D=[...gs.map(g=>norm(g,x,k)),...vs.map(g=>norm(g,x,k))],mid=(n-k)>>1;
 return D.reduce((z,a)=>D.reduce((y,b)=>y+a.c*b.c*joint(a,b,mid),z),0n);
};
const stat={fixtures:0,assignments:0,energyCalls:0,badEdges:0,trieLeaves:0,overlaps:0,allCubeComponents:0};
const literal=(gs,x)=>gs.reduce((y,g)=>y+gval(g,x),0n);
function xorMap(B,h){return B.reduce((z,b,i)=>z^((h>>i&1)?b:0),0)}
function makeLeaves(size,mark){
 const sorted=[...mark].sort((a,b)=>a-b),out=[];
 function go(lo,hi,a,b){if(a===b||hi===lo+1){out.push([lo,hi]);return}
  const mid=(lo+hi)>>1;let split=a;while(split<b&&sorted[split]<mid)split++;
  go(lo,mid,a,split);go(mid,hi,split,b);
 }go(0,size,0,sorted.length);return out;
}
function compressed(E,coords,d,dim,target,gs){
 const size=1<<d,marked=new Set(),bad=Array.from({length:d},()=>new Set());
 for(const [b,x]of E){marked.add(x);marked.add(x^(1<<b));bad[b].add(x);bad[b].add(x^(1<<b));}
 const L=makeLeaves(size,marked),P=L.map((_,i)=>i);
 stat.trieLeaves+=L.length;
 const root=i=>{while(i!==P[i]){P[i]=P[P[i]];i=P[i];}return i};
 for(let b=0;b<d;b++){
   const bit=1<<b,images=L.map(([lo,hi],i)=>{const a=hi-lo,j=bit>=a?lo^bit:lo;return [j,j+a,i]}).sort((a,b)=>a[0]-b[0]);
   let i=0,j=0;
   while(i<L.length&&j<L.length){
     const [a,z,k]=images[i],[p,q]=L[j];if(a<q&&p<z){
       stat.overlaps++;
       if(!(z===a+1&&q===p+1&&bad[b].has(L[k][0])))P[root(k)]=root(j);
     }
     if(z<=q)i++;if(q<=z)j++;
   }
 }
 const byRoot=new Map();for(let i=0;i<L.length;i++){
  const id=root(i),[lo,hi]=L[i],v=byRoot.get(id)??{w:0,rep:lo};v.w+=hi-lo;byRoot.set(id,v);
 }
 // Test every compressed component by exhaustive original equal-edge connectivity.
 const map=Array(size).fill(-1);for(let i=0;i<L.length;i++)for(let x=L[i][0];x<L[i][1];x++)map[x]=root(i);
 const seen=new Set();for(let x=0;x<size;x++)if(!seen.has(x)){
  const queue=[x];seen.add(x);
  for(let p=0;p<queue.length;p++)for(let b=0;b<d;b++){
   const y=queue[p]^(1<<b);if(!bad[b].has(queue[p])&&!seen.has(y)){seen.add(y);queue.push(y);}
  }
  if(queue.some(y=>map[y]!==map[x])||byRoot.get(map[x])?.w!==queue.length)throw Error("wrong compressed components");
  stat.allCubeComponents++;
 }
 return [...byRoot.values()].reduce((z,v)=>z+(literal(gs,dim[v.rep|coords])>=target?v.w:0),0);
}
let seed=21287933;const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>7)%n;
for(let n=4;n<=8;n++)for(let f=0;f<9;f++){
 const N=1<<n,B=Array.from({length:n},(_,i)=>1<<i),d=1+rand(n),size=1<<d;
 for(let p=0;p<4*n;p++){const i=rand(n),j=rand(n);if(i!==j)B[i]^=B[j];}
 const dim=Array.from({length:N},(_,i)=>xorMap(B,i)),inv=Array(N);dim.forEach((x,i)=>inv[x]=i);
 const gs=[];
 for(let p=d;p<n;p++)if(rand(2)){
  const c=BigInt(rand(9)-4),w=Array.from({length:n},(_,i)=>inv[1<<i]>>p&1),len=w.reduce(sum,0);
  for(let l=1;l<=len;l++)gs.push({w,b:l,c:l%2?c:-c});
 }
 for(let p=0;p<f%5;p++){const x=rand(N);gs.push({w:Array.from({length:n},(_,i)=>x>>i&1?1:-1),b:Array.from({length:n},(_,i)=>x>>i&1).reduce(sum,0),c:BigInt(1+rand(5))});}
 const value=dim.map(x=>literal(gs,x)),target=BigInt(rand(5)-2),groups=new Map();
 for(let b=0;b<d;b++){
  const vs=gs.map(g=>{const h=tr(g,B[b]);h.c=-h.c;return h}),listed=[];
  function explore(x,k){
   stat.energyCalls++;const e=energy(gs,vs,x,k,n);
   let truth=0n;for(let y=0;y<N;y++)if((y&((1<<k)-1))===x){const q=value[inv[y]]-value[inv[y^B[b]]];truth+=q*q;}
   if(e!==truth)throw Error("energy exact");
   if(!e)return;if(k===n){listed.push(x);return;}explore(x,k+1);explore(x|(1<<k),k+1);
  }explore(0,0);
  for(const x of listed){const y=inv[x],h=y&(size-1),q=y^h;if(!groups.has(q))groups.set(q,[]);groups.get(q).push([b,h]);stat.badEdges++;}
 }
 let got=0;
 for(let q=0;q<N;q+=size)got+=groups.has(q)?compressed(groups.get(q),q,d,dim,target,gs):value[q]>=target?size:0;
 if(got!==value.filter(x=>x>=target).length)throw Error("final count");
 stat.fixtures++;stat.assignments+=N;
}
console.log(JSON.stringify(stat));