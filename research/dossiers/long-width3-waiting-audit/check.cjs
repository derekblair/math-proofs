'use strict';
let seed=94581725, c={fixtures:0,zeros:0,products:0,waiting:0};
const rand=(n)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const ok=x=>{if(!x)throw Error('failed')};
for(let z=0;z<360;z++){
 const n=6+rand(4),end=(1<<n)-1,p=Array(n).fill(0);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(i===j-3||rand(9)===0)p[j]|=(1<<i)|p[i];
 const choices=(m,D=end)=>p.map((v,i)=>((D>>i&1)&&!(m>>i&1)&&!(v&~m))?i:-1).filter(i=>i>=0);
 const F=Array(end+1).fill(0);F[end]=1;
 for(let I=end-1;I>=0;I--)for(const j of choices(I))F[I]+=F[I|1<<j];
 let L=0, k=rand(n-2);while(k--){const C=choices(L);L|=1<<C[rand(C.length)]}
 const frontier=choices(L).reduce((a,v)=>a|1<<v,0),D=L|frontier;
 const e=Array(end+1).fill(0);e[0]=1;
 for(let I=0;I<=end;I++)if((I&~D)===0&&e[I])for(const j of choices(I,D))e[I|1<<j]+=e[I];
 const ids=e.map((v,i)=>v?i:-1).filter(i=>i>=0), E={};
 for(const I of ids){const C=choices(I,D);E[I]=F[I]-C.reduce((a,j)=>a+F[I|1<<j],0);ok(E[I]>=0);if(!(I&frontier)||ids.some(J=>(J&I)===I&&choices(J,D).length===3)){ok(E[I]===0);c.zeros++}}
 for(const I of ids){const C=choices(I,D);for(const j of C){const J=I|1<<j;ok(F[I]*E[J]>=E[I]*F[J]);c.products++;for(const k of C)if(k>j){ok(F[I]*F[J|1<<k]>=F[J]*F[I|1<<k]);c.products++}}}
 for(let s=0;s<n;s++)for(let t=0;t<n;t++)if(s!==t&&(D>>s&1)&&(D>>t&1)&&!(p[t]>>s&1)&&!(p[s]>>t&1)){
 const rem=Array(end+1).fill(0);
 for(let I=end-1;I>=0;I--)if(!(I&(1<<s|1<<t)))for(const j of choices(I))if(j!==s)rem[I]+=j===t?F[I|1<<j]:rem[I|1<<j];
 if(3*rem[0]>F[0])continue;
 let A=0;for(const I of ids)if(!(I>>s&1)&&choices(I,D).includes(t))A+=e[I]*F[I|1<<t];
 ok(A<=rem[0]);const J=ids.filter(I=>!(I&(1<<s|1<<t))&&!(p[t]&~(I|p[s]))&&E[I]>0);
 for(const K of J.length?[J,...J.map(I=>[I])]:[]){
 const H=K.reduce((a,b)=>a&b,D)|p[s], mass=K.reduce((a,I)=>a+e[I]*E[I],0);
 ok((rem[0]-A)*F[H]>=F[H|1<<t]*mass);
 ok((F[0]-3*A)*F[H]>=3*F[H|1<<t]*mass);c.waiting++;
 }
 }
 c.fixtures++;
}
console.log(JSON.stringify(c));
