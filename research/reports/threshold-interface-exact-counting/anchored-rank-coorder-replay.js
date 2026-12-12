'use strict';
console.log(JSON.stringify((() => {
 const prng=(()=>{let s=0x14a77;return m=>((s=(Math.imul(s,1664525)+1013904223)>>>0)>>>10)%m})();
 const rng=prng, seq=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)), mod=(a,p)=>((a%p)+p)%p;
 let rankCases=0,rankEntries=0,orderCases=0,pairCounts=0,cellsTested=0;
 for (let it=0;it<250;it++){
   let p=[2,3,5,7][it%4], b=2+((it>>2)%3),r=1+((it>>3)%3),F=seq(1<<r,()=>rng(p)), anchor=rng(1<<r),N=b**r;
   if(N>100)continue;
   const digits=seq(N,i=>seq(r,j=>Math.floor(i/b**j)%b));
   let M=digits.map(a=>digits.map(c=>F[a.reduce((s,x,h)=>s|((+(x<c[h]||(x===c[h]&&(anchor>>h&1))))<<h),0)]));
   rankEntries+=N*N;
   let q=0;
   for(let c=0;c<N;c++){
     let z=q;while(z<N&&M[z][c]===0)z++;if(z===N)continue;
     [M[z],M[q]]=[M[q],M[z]];
     let d=1;while(mod(d*M[q][c],p)!==1)d++;
     for(let i=q+1;i<N;i++){let t=mod(d*M[i][c],p);if(t)for(let j=c;j<N;j++)M[i][j]=mod(M[i][j]-t*M[q][j],p);}
     q++;
   }
   let want=0;
   for(let S=0;S<1<<r;S++){
     let cnt=0,s=0,sz=0;
     for(let i=0;i<r;i++)sz+=S>>i&1;
     for(let T=S;;T=(T-1)&S){
       let w=0,z=anchor&~S;for(let h=0;h<r;h++)w+=T>>h&1;
       cnt+=((sz-w)&1?-1:1)*F[z|T];if(!T)break;
     }
     if(mod(cnt,p))want+=(b-1)**sz;
   }
   if(q!==want)throw Error(JSON.stringify({p,b,r,F,anchor,q,want}));
   rankCases++;
 }
 for(let t=0;t<100;t++){
   let n=2+t%5,d=4+(t>>2)%10,q=1+(t>>3)%3,r=q+2+(t>>5)%3;
   let A=seq(q,()=>seq(n,()=>seq(d,()=>rng(17)))),B=seq(q,()=>seq(d,()=>seq(n,()=>rng(17))));
   let F=seq(1<<r,()=>rng(2)), part=seq(r,i=>i%q), dir=seq(r,()=>rng(2));
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
     let rank=seq(q,h=>{let P=seq(d,k=>k).sort((k,k2)=>A[h][i][k]+B[h][k][j]-A[h][i][k2]-B[h][k2][j]||k-k2);return seq(d,z=>P.indexOf(z));});
     let t=seq(r,()=>rng(d+1));
     let query=(h,k)=>(dir[h]?rank[part[h]][k]>=d-t[h]:rank[part[h]][k]<t[h]);
     let brute=seq(d,k=>F[seq(r,h=>(+query(h,k))<<h).reduce((a,b)=>a|b,0)]).reduce((a,b)=>a+b,0);
     let cuts=seq(q,g=>[...new Set([0,d,...t.map((z,h)=>part[h]===g?(dir[h]?d-z:z):0)])].sort((a,b)=>a-b));
     function visit(h,range){
       if(h===q){
         let mask=0;for(let l=0;l<r;l++){let x=range[part[l]][0];mask|=(+(dir[l]?x>=d-t[l]:x<t[l]))<<l}
         let good=0;for(let k=0;k<d;k++)if(range.every(([a,b],g)=>rank[g][k]>=a&&rank[g][k]<b))good++;
         cellsTested++;return F[mask]*good;
       }
       let a=0;for(let k=1;k<cuts[h].length;k++)a+=visit(h+1,range.concat([[cuts[h][k-1],cuts[h][k]]]));return a;
     }
     if(visit(0,[])!==brute)throw Error("co-order cell error");pairCounts++;
   }
   orderCases++;
 }
 return {rankCases,rankEntries,orderCases,pairCounts,cellsTested};
})()));
