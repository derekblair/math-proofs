import assert from 'node:assert/strict';
let state=71329;
function random(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/2**32*n);}
const seq=n=>Array.from({length:n},(_,i)=>i);
function perm(n){let a=seq(n);for(let j=n-1;j>0;j--){let k=random(j+1);[a[j],a[k]]=[a[k],a[j]];}return a;}
let cases=0, checked=0, squares=0;
for(let r of [2,3,5])for(let s of [2,3,4])for(let run of seq(6)){
 const n=15*4**(s-1)+2*r+1;
 const A=seq(n-1).map(()=>perm(s)),B=seq(n-r).map(()=>perm(s));
 const g=[seq(s)];
 for(let a of A)g.push(g.at(-1).map(x=>a[x]));
 const p=(i,x)=>g[i+r].indexOf(B[i][g[i][x]]);
 const out=new Map;
 const add=(a,b)=>{
   if(!out.has(a))out.set(a,new Set);
   if(!out.has(b))out.set(b,new Set);
   out.get(a).add(b);out.get(b).add(a);
 };
 const H=(i,x)=>i*s+x,K=(i,x,t)=>n*s+2*(i*s+x)+(t===r?1:0);
 for(let i=0;i<n;i++)for(let x=0;x<s;x++){
   for(let t of [1,r])if(i+t<n){
     const y=(t===1?A:B)[i][x];
     add(H(i,x),K(i,x,t));add(K(i,x,t),H(i+t,y));
   }
   if(i+r<n)add(K(i,x,1),K(i,x,r));
 }
 const h=(i,x)=>H(i,g[i][x]);
 const path=pts=>pts.flatMap(([i,x],k)=>{
   let [j,y]=pts[(k+1)%pts.length];if(i<j)return [h(i,x),K(i,g[i][x],j-i)];
   return [h(i,x),K(j,g[j][y],i-j)];
 });
 const valid=cyc=>{
   assert.equal(new Set(cyc).size,cyc.length);
   assert(cyc.every((x,i)=>out.get(x)?.has(cyc[(i+1)%cyc.length])));
 };
 let found,seen=new Map;
 for(let j=0;j<s;j++){
   let k=15*4**j;
   if(p(k,0)===0&&p(k+1,0)===0){found=[k];break;}
   if(p(k,0)===0)k++;
   const y=p(k,0);
   if(seen.has(y)){found=[seen.get(y),k,y,j];break;}
   seen.set(y,k);
 }
 assert(found);
 if(found.length===1){
   const [i]=found;const c=path([[i,0],[i+1,0],[i+1+r,0],[i+r,0]]);
   assert.equal(c.length,8);valid(c);squares++;
 }else{
   const [i,j,y,q]=found,d=j-i;
   const pts=[[i,0],...seq(d+1).map(t=>[i+r+t,y]),...seq(d).map(t=>[j-t,0])];
   const base=path(pts);valid(base);assert.equal(base.length,4*d+4);
   const detach=base.indexOf(h(i,0));
   const opts=[];
   for(let [k,x] of pts){
      const id=h(k,x),z=base.indexOf(id);
      const adj=[base[(z+base.length-1)%base.length],base[(z+1)%base.length]];
      const c1=K(k,g[k][x],1),cr=K(k,g[k][x],r);
      const has1=adj.includes(c1),hasr=adj.includes(cr);
      if(has1!==hasr){
         const chosen=has1?c1:cr, other=has1?cr:c1;
         assert(!base.includes(other));
         const ep=base[(z+1)%base.length]===chosen?z:(z+base.length-1)%base.length;
         opts.push([ep,other]);
      }
   }
   assert.equal(opts.length,2*d);
   assert.equal(new Set(opts.map(([k])=>k)).size,opts.length);
   assert.equal(new Set(opts.map(([,m])=>m)).size,opts.length);
   const emit=(a,drop)=>{
     const insert=new Map(opts.slice(0,a));
     const cyc=base.flatMap((z,i)=>i===detach&&drop?[]:insert.has(i)?[z,insert.get(i)]:[z]);
     valid(cyc);assert.equal(cyc.length,base.length+a-Number(drop));checked++;
   };
   for(let a=0;a<=opts.length;a++){emit(a,false);emit(a,true);}
   const Q=64*4**q;
   assert(4*d+3<=Q&&Q<=6*d+4&&(Q&(Q-1))===0);
 }
 cases++;
}
console.log(JSON.stringify({cases,squares,checked}));
