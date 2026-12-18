"use strict";
const negCap=require('./neg-refine.js');const D=8,H=49, bit=(i)=>1n<<BigInt(i);
const pop=x=>{let n=0;while(x){n++;x&=x-1;}return n;};
function models(h){
 const pairs=[];for(let i=0;i<h;i++)for(let j=i+2;j<h;j++)pairs.push([i,j]);
 const result=[];
 for(let mask=0;mask<1<<pairs.length;mask++){
  const out=Array(h).fill(0);for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)out[i]|=1<<j;
  for(let k=0;k<pairs.length;k++)if(mask>>k&1){const [i,j]=pairs[k];out[i]^=1<<j;out[j]|=1<<i;}
  const forward=h*(h-1)/2-pop(mask),dp=new Uint8Array(1<<h);
  for(let A=1;A<1<<h;A++)for(let R=A;R;R&=R-1){
   const b=R&-R,u=31-Math.clz32(b);
   dp[A]=Math.max(dp[A],dp[A^b]+pop(out[u]&A));
  }
  if(dp[(1<<h)-1]!==forward)continue;
  const dl=[],dr=[];
  for(let i=0;i<h;i++){
   dl[i]=i-2*pop(out[i]&((1<<i)-1));
   dr[i]=2*pop(out[i]>>>(i+1))-(h-1-i);
  }
  result.push({out,dl,dr});
 }
 return result;
}
const modelSets=require('./median-join.js');
function width8Models(){
 const h=8;
 const A=modelSets(h)[h].map(({word})=>{
  const out=Array(h).fill(0);
  for(let j=1;j<h;j++)for(let i=0;i<j;i++){
   const k=(j-1)*(j-2)/2+i;
   if(j-i>1&&(word>>>k&1))out[j]|=1<<i;
   else out[i]|=1<<j;
  }
  const dl=[],dr=[];
  for(let i=0;i<h;i++){
   dl[i]=i-2*pop(out[i]&((1<<i)-1));
   dr[i]=2*pop(out[i]>>>(i+1))-(h-1-i);
  }
  return {out,dl,dr};
 });
 console.error("width8 exact median count",A.length);
 return A;
}
const mm=new Map();
function shapes(forest,max){
 const answer=[];
 // Numeric fixed-width components ensure lexical ancestor/preorder compatibility.
 const label=(s,i)=>s+'/'+String(i).padStart(2,'0');
 const tag=(p,i,c,s)=>({p,c,s:label(s,i)});
 const root={b:18,pos:forest,d:0};
 function core(q){
  const nodes=[root,...Array(q).fill(null)],parents=[-1,...Array(q).fill(0)],neg=[false,...Array(q).fill(true)];
  function make(frontier,last){
   const C={rule:parents.slice(),neg:neg.slice(),L:[[0,D-q,0]],R:[]};
   for(let i=1;i<nodes.length;i++)if(nodes[i]){
    let m=nodes[i].b-1, leaves=nodes[i].l;
    for(const p of nodes[i].pos){m-=p.b;leaves-=p.l;}
    if(m>0)C.L.push([i,m,negCap(m,leaves)]);
   }
   for(const {p,c} of frontier)C.R.push([p,c.b,c.d]);
   if(C.L.concat(C.R).reduce((s,j)=>s+j[1],0)+nodes.length!==26)throw Error("group core mass conservation");
   answer.push(C);
   if(nodes.length===max)return;
   for(let i=0;i<frontier.length;i++){
    const {p,c,s}=frontier[i];if(s<=last)continue;
    nodes.push(c);parents.push(p);neg.push(false);
    const newF=frontier.slice(0,i).concat(frontier.slice(i+1),c.pos.map((x,j)=>tag(nodes.length-1,j,x,s)));
    make(newF,s);nodes.pop();parents.pop();neg.pop();
   }
  }
  make(forest.map((x,i)=>tag(0,i,x,'')),'');
 }
 for(let q=0;q<max;q++)core(q);
 return answer.sort((a,b)=>b.rule.length-a.rule.length);
}
function width(J,pos,delta){
 const a=J.map(([i,b,s])=>[2*s+delta[pos[i]],b]).sort((u,v)=>v[0]-u[0]);
 let q=0,z=0;for(const [off,b] of a){q+=b;z=Math.max(z,2*q+off-1);}return z;
}
function verify(C,pos,O,W,side){
 const h=O.length;
 const T=C.map(([i,b,s])=>{
  const a=pos[i],d=(side===0?a:h-1-a);
  let c=0;
  if(side===0){for(let z=0;z<a;z++)c+=O[z]>>a&1;}
  else {for(let z=a+1;z<h;z++)c+=O[a]>>z&1;}
  return [Math.floor((W+d+1)/2)-c-s,b];
 }).sort((u,v)=>u[0]-v[0]);
 let q=0;return T.every(([k,b])=>(q+=b)<=k);
}
function run(forest,h){
 if(!mm.has(h)){const M=h===8?width8Models():models(h);if(h===7)console.error("width7 modelcount",M.length);if(h<7&&M.length!==({3:2,4:4,5:17,6:108,7:1144})[h])throw Error('median inventory');mm.set(h,M);}
 const max=H-h,F=shapes(forest,h),saves=[];
 let live=bit(max+1)-1n;
 for(const M of mm.get(h)){
  let cov=0n;const Cb=[];
  function add(C,pos){
   const a=width(C.L,pos,M.dl),b=width(C.R,pos,M.dr);if(a+b>max)return;
   const interval=(bit(max-b+1)-bit(a))&live;
   if((interval&~cov)===0n)return;
   cov|=interval;Cb.push([C,pos.slice(),interval]);
  }
  for(const C of F){
   const pos=[];
   function recur(i,used){
    if(cov===live)return;
    if(i===C.rule.length){add(C,pos);return;}
    for(let p=0;p<h;p++){
     if(used>>p&1)continue;
     if(i){const a=pos[C.rule[i]];if(!(C.neg[i]?M.out[p]>>a&1:M.out[a]>>p&1))continue;}
     pos[i]=p;recur(i+1,used|1<<p);
    }
   }
   recur(0,0);if(cov===live)break;
  }
  live&=cov;if(!live)return null;
  saves.push([M,Cb]);
 }
 let L=0;while(!(live&bit(L)))L++;
 const R=max-L;
 for(const [M,wit] of saves){
  const [C,p]=wit.find(a=>a[2]&bit(L));
  if(!verify(C.L,p,M.out,L,0)||!verify(C.R,p,M.out,R,1))throw Error("independent grouped deadlines");
 }
 return {h,L,R,models:saves.length};
}
module.exports={run};
