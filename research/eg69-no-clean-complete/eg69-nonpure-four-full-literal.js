"use strict";
let total=0,shape=0,cycles={};
for(let d=0;d<=2;d++)for(let g=0;g<=3;g++){
 for(let u=0;u<4;u++)for(let v=0;v<4;v++){
  const G=[[]],par=[0],depth=[0];
  function add(z){const w=G.length;G.push([z]);G[z].push(w);par.push(z);depth.push(depth[z]+1);return w;}
  let D=g;const leaves=[];
  for(let i=0;i<3;i++){
   let L=add(0);const stock=[];
   for(let j=0;j<2;j++){
    const x=add(L),def=i*2+j<d,children=[];
    for(let k=0;k<(def?1:2);k++){
     const y=add(x),n=D?1:2;
     if(D)D--;
     for(let z=0;z<n;z++)children.push([y,add(y)]);
    }
    stock.push(children);
   }
   leaves.push(stock);
  }
  const p=depth.filter(x=>x%2===0).length,q=G.length-p;
  if(p!==31-2*d-g||q!==15-d||D)throw [d,g,p,q,D];
  shape++;
  // Fix a common depth-three child in each of branches 1 and 2.
  const branch=[1,2].map(i=>{
   let V=leaves[i][0],id=V[0][0];return V.filter(x=>x[0]===id);
  });
  const L=G.length,M=L+1;G.push([],[]);
  const paths=[];
  for(let i=0;i<2;i++){
   const a=branch[i][u%branch[i].length],b=branch[i][v%branch[i].length];
   G[L].push(a[1]);G[a[1]].push(L);G[M].push(b[1]);G[b[1]].push(M);
   paths.push(a[1]===b[1]?[L,a[1],M]:[L,a[1],a[0],b[1],M]);
  }
  const C=paths[0].concat(paths[1].slice(1,-1).reverse()),n=C.length;
  if(![4,6,8].includes(n)||new Set(C).size!==n||!C.every((x,i)=>G[x].includes(C[(i+1)%n])))throw [d,g,C];
  cycles[n]=(cycles[n]||0)+1;total++;
 }
}
console.log(JSON.stringify({total,shape,cycles}));
