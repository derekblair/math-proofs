"use strict";
const d=[0,1,0,1,0,1,0,1,1];
function cycles(p){
 const seen=new Uint8Array(p.length);let count=0;
 for(let v=0;v<p.length;v++)if(!seen[v]){
   let u=v;do{if(seen[u])throw Error("not a permutation");seen[u]=1;u=p[u];}while(u!==v);count++;
 }
 return count;
}
const mod=(v,m)=>(v+m)%m;
function audit(m,all){
 const n=9*m,h=[],f=[],inv=[],labels=[],idx=(v,t)=>v*m+mod(t,m);
 for(let v=0;v<9;v++)for(let t=0;t<m;t++){
  const x=idx(v,t);h[x]=idx((v+1)%9,t+(v===8?1:0));f[x]=idx((v+3)%9,t+(v===7?1:0));inv[f[x]]=x;labels[x]=mod(t+d[v],m);
 }
 const alt=h.map(y=>inv[y]); if(cycles(alt)!==m||alt.some((y,x)=>labels[y]!==labels[x]))throw Error("incidence orbit");
 if(cycles(h)!==1)throw Error("underlying Hamilton");
 let good=0;
 if(all)for(let a=0;a<(1<<m);a++){
  let independent=true;for(let j=0;j<m;j++)if((a>>j&1)&&(a>>((j+1)%m)&1)){independent=false;break;}
  const cc=cycles(h.map((v,x)=>a>>labels[x]&1?f[x]:v));
  if((cc===1)!==independent)throw Error("wrong Lucas description");
  if(cc===1)good++;
 }
 else for(let j=0;j<m;j++)if(cycles(h.map((v,x)=>labels[x]===j?f[x]:v))!==1)throw Error("single switch");
 if(all){
  let x=2,y=1;for(let j=0;j<m;j++)[x,y]=[y,x+y];
  if(good!==x)throw Error("Lucas count");
 }
 return {m,good,examined:all?1<<m:0};
}
const checked=[];for(let m=2;m<=16;m++)checked.push(audit(m,true));
const single=[17,23,51,101].map(m=>audit(m,false));
console.log({checked,single,choices:checked.reduce((n,x)=>n+x.examined,0)});
