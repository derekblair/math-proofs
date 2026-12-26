"use strict";
const assert=(b,s)=>{if(!b)throw Error(s);};
const gen=n=>[...Array(n).keys()], data=4;
const mod=(x,p)=>((x%p)+p)%p, at=(x,j)=>x>>j&1, dot=(a,v)=>a.reduce((s,x,i)=>s+v[i]*x,0);
let core=0,guards=0,rawBits=0;
for(const p of [11,17,23])for(const base of [4,8]){
 const G=[[0,1],[2,3],[1,3]], w=[4,-3,2], grades=[0,1,2,3,4,5,6], J=grades.length;
 const qb=3, L=Math.ceil(Math.log2(Math.max(p-1,(1<<(qb-1))*p)+1)/Math.log2(base)), B=5, off=12;
 const cd=gen(J).map(j=>{
   const a=[mod(-grades[j],p),...w.map(y=>mod(y,p)),...gen(qb).map(i=>-p*(1<<i))];
   return gen(L).map(l=>a.map(y=>Math.sign(y)*(Math.floor(Math.abs(y)/base**l)%base)));
 });
 for(let h=0;h<1<<data;h++){
   const inb=gen(data).map(i=>at(h,i));
   const g=G.map(([a,b])=>+(inb[a]+inb[b]>=1));
   const wa=dot(w,g), expect=grades.includes(wa);let survivors=0;
   for(let j=0;j<=J;j++){
     let qcanon=-1, ccanon=null;
     for(let q=0;q<(1<<qb);q++) {
       const v=[1,...g,...gen(qb).map(i=>at(q,i))];
       const C=[0], raws=j<J?cd[j].map(c=>dot(c,v)):Array(L).fill(0);
       let okay=true;
       for(let ll=0;ll<L;ll++){const v=raws[ll]+C[ll];if(v%base!==0){okay=false;break;}C.push(v/base);}
       okay=okay&&C[L]===0&&j<J;
       if(okay){++survivors;qcanon=q;ccanon=C;}
       const candidates=[Array(L-1).fill(0),Array(L-1).fill(-off)];
       if(okay){candidates.push(C.slice(1,L));if(L>1)candidates.push([C[1]+1,...C.slice(2,L)]);}
       for(const cs of candidates){
         const cs2=[0,...cs,0];
         const p1=-(j===J?1:0)-gen(J).reduce((f,k)=>f+ +(j===k)*cd[k].reduce((s,a,l)=>s+(dot(a,v)+cs2[l]-base*cs2[l+1])**2,0),0);
         let p2=-(j===J?1:0);
         for(let k=0;k<J;k++)for(let l=0;l<L;l++){
           const a=[...cd[k][l], cs2[l]-base*cs2[l+1]], V=[...v,1];
           for(let r=0;r<a.length;r++)for(let s=r;s<a.length;s++){
             const count=+(j===k&&V[r]===1&&V[s]===1);
             p2-=a[r]*a[s]*(r===s?1:2)*count;
           }
         }
         assert(p1===p2,"selector expansion");
         const z=okay&&cs.every((x,l)=>x===C[l+1]);
         assert((p1===0)===z,"single instance acceptance");
         ++guards;
       }
     }
     if(qcanon>=0)assert(ccanon.every(x=>x>=-off&&x<(1<<B)-off),"carry witness cannot be represented");
   }
   assert(survivors===+expect,"global parsimonious witness count");
   ++core;
 }
 rawBits+=qb+(L-1)*B+3;
}
console.log(JSON.stringify({core,guards,rawBits}));
