"use strict";
// Along each completion, the four bits indicate membership of e,f,m1,m2 in one designated cycle.
// For split closures orient toward e; for joined closures orient toward their joint cycle.
const D=[[1,1,0,0],[1,1,0,0],[0,0,0,0]],P=[[0,0,1,1],[0,0,1,1],[0,0,0,0]];
for(let t=0;t<3;t++){
 let w=Array(16).fill(0);
 for(let s=0;s<4;s++){w[1|(s<<2)]=P[t][s];for(let u=0;u<3;u++)if(u!==t)w[3|(s<<2)]^=D[u][s];}
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(const same of [0,1]) {
   const x=w.reduce((p,c,k)=>p^(c&(+((k>>i&1)===(k>>j&1))===same)),0);
   if(x)throw Error('pair parity failed');
 }
}
console.log("All abstract pair parities verified; this is not a graph fixture.");
