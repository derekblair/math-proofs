"use strict";

function replayCassiniMargins(){
 const seq=n=>Array.from({length:n},(_,i)=>i), b=i=>1n<<BigInt(i);
 function assert(ok,x){if(!ok)throw Error(JSON.stringify(x));}
 function poset(l,h,r,x,z,caps=false){
   const n=l+h.length+r, p=seq(n).map(()=>0n);
   for(let j=0;j<n;j++)for(let i=0;i<j;i++){
     const a=i<l?0:i<l+h.length?1:2, d=j<l?0:j<l+h.length?1:2;
     if(a===d?(a===1?Boolean(h[j-l]&(1<<(i-l))):j-i>=2&&!(caps&&(j<3||i>=n-3))):!(i===l-1&&j===l+x)&&!(i===l+z&&j===l+h.length))p[j]|=b(i);
   }
   return p;
 }
 function tally(p, comparisons){
   const n=p.length, all=b(n)-1n,memo=new Map;
   function go(mask){
     if(mask===all){const x=Array(1<<comparisons.length).fill(0n);x[0]=1n;return x;}
     if(memo.has(mask))return memo.get(mask);
     const row=Array(1<<comparisons.length).fill(0n);
     for(let j=0;j<n;j++)if(!(mask&b(j))&&!(p[j]&~mask)){
       let flags=0;
       comparisons.forEach(([u,v],k)=>{if(j===v&&(mask&b(u)))flags|=1<<(comparisons.length-1-k);});
       const values=go(mask|b(j));
       values.forEach((val,k)=>{row[k|flags]+=val;});
     }
     memo.set(mask,row);return row;
   }
   return go(0n);
 }
 function deg(p){
   return Math.max(...seq(p.length).map(j=>seq(p.length).filter(i=>i!==j&&!(p[Math.max(i,j)]&b(Math.min(i,j)))).length));
 }
 const F=[0n,1n];for(let i=2;i<=258;i++)F.push(F[i-1]+F[i-2]);
 let instances=0,totalCounts=0,frames=0,capCases=0,equalTotals=0,validRelations=0;
 for(let m=2;m<=34;m++){
   const gold=[[m,m],[m-1,m+1],[m+1,m-1]];
   const bal=[[m,m],[m+1,m-1]];
   const C=m%2?-1n:1n;
   for(const [l,r] of gold){
     const p=poset(l,[0,0,1,2],r,0,2);
     assert(deg(p)===3,{l,r,kind:"gold"});
     const cells=tally(p,[[l,l+1],[l+1,l+2]]);
     const w=[F[l+1]*F[r+1],F[l]*F[r+1],F[l+1]*F[r],F[l]*F[r]];
     const table=[[0,0,0,0],[3,0,2,0],[1,1,0,0],[2,2,1,1]];
     table.forEach((row,i)=>assert(cells[i]===row.reduce((s,z,j)=>s+BigInt(z)*w[j],0n),{l,r,i}));
     const total=cells.reduce((s,v)=>s+v,0n);
     const slack=cells.map((v,i)=>total-2n*v-cells[i^1]);
     assert(slack[3]===(l===m?C:l===m-1?-3n*C:0n)&&slack.slice(0,3).every(x=>x>0n),{l,r});
     instances++;totalCounts+=4;
   }
   for(const [l,r] of bal){
     const p=poset(l,[0,0,0,1,2,15],r,1,4);
     assert(deg(p)===5,{l,r,kind:"balance"});
     const cells=tally(p,[[l+4,l+3]]);
     const total=cells[0]+cells[1];
     assert(3n*cells[1]-total===(l===m?3n*C:-15n*C),{l,r});
     assert(3n*cells[1]<2n*total,{l,r});
     instances++;totalCounts+=2;
   }
   const window=(p,l,h,k)=>p.slice(l-k,l+h+k).map(x=>String((x>>BigInt(l-k))&(b(h+2*k)-1n)));
   const g1=window(poset(m,[0,0,1,2],m,0,2),m,4,m-1);
   const g2=window(poset(m-1,[0,0,1,2],m+1,0,2),m-1,4,m-1);
   assert(JSON.stringify(g1)===JSON.stringify(g2),{m});
   const p1=window(poset(m,[0,0,0,1,2,15],m,1,4),m,6,m-1);
   const p2=window(poset(m+1,[0,0,0,1,2,15],m-1,1,4),m+1,6,m-1);
   assert(JSON.stringify(p1)===JSON.stringify(p2),{m});
   frames+=2;
   if(m>=4){
     const p=poset(m,[0,0,1,2],m,0,2,true),q=poset(m,[0,0,0,1,2,15],m,1,4,true);
     const cells=tally(p,[[m,m+1],[m+1,m+2]]);
     const T=cells.reduce((s,x)=>s+x,0n);
     const sl=cells.map((v,i)=>T-2n*v-cells[i^1]);
     assert(deg(p)===3&&sl[3]===-20n*C&&sl.slice(0,3).every(x=>x>0n),{m});
     const v=tally(q,[[m+4,m+3]]);
     assert(deg(q)===5&&2n*v[1]-v[0]===-60n*C,{m});
     assert(JSON.stringify(window(p,m,4,m-3))===JSON.stringify(window(poset(m,[0,0,1,2],m,0,2),m,4,m-3)),{m});
     assert(JSON.stringify(window(q,m,6,m-3))===JSON.stringify(window(poset(m,[0,0,0,1,2,15],m,1,4),m,6,m-3)),{m});

     const ordinaryP=poset(m,[0,0,1,2],m,0,2), ordinaryQ=poset(m,[0,0,0,1,2,15],m,1,4);
     for(const r of [p,q,ordinaryP,ordinaryQ]){
       for(let j=0;j<r.length;j++)for(let i=0;i<j;i++)if(r[j]&b(i)){
         assert(!(r[i]&~r[j]),{m,i,j,kind:"transitivity"});validRelations++;
       }
     }
     if(m<=17){
       const add=(a,c)=>a.concat(c.map(x=>(x<<BigInt(a.length))|(b(a.length)-1n)));
       for(const [left,right,queries] of [[p,ordinaryP,[[m,m+1],[m+1,m+2]]],[q,ordinaryQ,[[m+4,m+3]]]]){
         const X=tally(add(left,right),queries), Y=tally(add(right,left),queries);
         const Tl=tally(left,[])[0], Tr=tally(right,[])[0], Ql=tally(left,queries), Qr=tally(right,queries);
         assert(X.reduce((s,u)=>s+u,0n)===Tl*Tr&&Y.reduce((s,u)=>s+u,0n)===Tl*Tr,{m,kind:"product"});
         assert(X.every((a,i)=>a===Ql[i]*Tr)&&Y.every((a,i)=>a===Qr[i]*Tl),{m,kind:"same conditional"});
         equalTotals++;
       }
     }
     capCases+=2;instances+=2;totalCounts+=6;frames+=2;
   }
 }
 return {instances,totalCounts,frames,capCases,equalTotals,validRelations};
}
console.log(JSON.stringify(replayCassiniMargins(), null, 2));
