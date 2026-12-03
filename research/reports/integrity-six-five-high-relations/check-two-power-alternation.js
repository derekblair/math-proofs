'use strict';
// Exact logarithmic arithmetic for log(2)/log(3), no numerical sign decisions.
const abs=x=>x<0?-x:x;
const cache=new Map();
function sign(a,b){
 if(!a||!b||Math.sign(a)===Math.sign(b))return Math.sign(a||b);
 const k=a+':'+b;if(cache.has(k))return cache.get(k);
 const d=(2n**BigInt(abs(a)))-(3n**BigInt(abs(b)));
 const s=Math.sign(a)*(d>0n?1:d<0n?-1:0);cache.set(k,s);return s;
}
const Q=(a=0,b=0,d=1)=>[a,b,d];
const I=k=>Q(0,k), sub=([a,b,c],[d,e,f])=>Q(a*f-c*d,b*f-c*e,c*f),
 add=(x,[a,b,c])=>sub(x,Q(-a,-b,c)), mul=([a,b,c],k)=>Q(a*k,b*k,c),
 div=([a,b,c],k)=>Q(a,b,c*k),
 cmp=(x,y)=>{const [a,b]=sub(x,y);return sign(a,b)};
const lt=(a,b)=>cmp(a,b)<0, min=(a,b)=>lt(a,b)?a:b, max=(a,b)=>lt(a,b)?b:a;
function floor(x){let n=Math.floor((x[0]*(Math.log(2)/Math.log(3))+x[1])/x[2]);
 while(lt(x,I(n)))n--;while(!lt(x,I(n+1)))n++;return n;}
function arcs(terms){
 const J=[];
 for(const [p,a,b] of terms)for(let j=floor(a)-1;j<=p+floor(b)+2;j++){
  const l=div(sub(I(j),b),p),u=div(sub(I(j),a),p);
  if(lt(l,u)&&lt(l,I(1))&&lt(I(0),u))J.push([l,u]);
 }
 return J;
}
const inside=(arcs,z)=>arcs.some(([l,u])=>lt(l,z)&&lt(z,u));
function fate(terms,D){
 const L=arcs(terms),P=[I(0),I(1),...L.flatMap(z=>z.map(q=>max(I(0),min(I(1),q))))].sort(cmp);
 const E=P.filter((z,i)=>i===0||cmp(P[i-1],z));
 for(let i=1;i<E.length;i++)if(!inside(L,div(add(E[i-1],E[i]),2)))return {infinitely:true,L};
 const single=E.slice(0,-1).filter(z=>!inside(L,z)).flatMap(([a,b,c])=>{
  return (D*a)%c===0&&b%c===0&&D*a>=0?[D*a/c]:[];
 });
 return {infinitely:false,single:[...new Set(single)],L};
}
{
 const an=[[1,I(0),I(1)]], hole=[[1,I(0),Q(1,0)]], j=72,p=60;
 const shifted=[[1,Q(-j,p),Q(-j,p+1)]];
 if(JSON.stringify(fate(an,1).single)!=='[0]'||!fate(hole,1).infinitely||
    JSON.stringify(fate(shifted,1).single)!=='[72]')throw Error('circle exact endpoint tests');
}
let seed=4128477,r=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
let assertions=0, finite=0, open=0;
for(let t=0;t<260;t++){
 const D=1+r(4),terms=Array.from({length:1+r(5)},()=>{
  const p=1+r(6),a=Q(r(7)-3,1+r(7),1+r(5)),w=Q(r(5),1+r(5),1+r(6));return [p,a,add(a,w)];
 });
 const f=fate(terms,D);if(f.infinitely)open++;else finite++;
 for(let m=18;m<130;m++){
  const x=Q(m,0,D),z=sub(x,I(floor(x)));
  const reference=terms.some(([p,a,b])=>{
   const hi=add(mul(x,p),b),lo=add(mul(x,p),a),n=Math.max(0,floor(lo)+1);
   return lt(I(n),hi);
  });
  if(reference!==inside(f.L,z))throw Error('phase layer');
  if(!f.infinitely&&reference===f.single.includes(m))throw Error('missed isolated phase');
  assertions++;
 }
}
console.log({graphs:260,assertions,finite,open});
