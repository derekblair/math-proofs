"use strict";
function classify(F,cap=null){
 const n=F.flat().length,V=[...Array(n).keys()],R=V.map(i=>[i,(i+1)%n]),B=F.flatMap(c=>c.map((a,i)=>[a,c[(i+1)%c.length]])),A=V.map(()=>[]);
 const E=R.concat(B),key=(x,y)=>Math.min(x,y)*n+Math.max(x,y),ei=new Map(E.map(([x,y],i)=>[key(x,y),i]));
 const rm=F.map(c=>c.reduce((s,x)=>s|1<<x,0));
 const img=V.map(x=>F.findIndex(c=>c.includes(x)));
 for(const [a,b]of E){A[a].push(b);A[b].push(a)}
 const H=[],q=[0],qu=[...V],bm=B.reduce((o,[x],i)=>(o[x]=i,o),[]);
 function rec(x,M){
  if(q.length===n){
   if(q[1]>q.at(-1)||!ei.has(key(x,0)))return;
   const h=[...q];let used=new Set(h.map((v,i)=>key(v,h[(i+1)%n]))),bad=new Map,Fp=[],fpid=V.map(()=>-1), ad=V.map(()=>[]);
   for(const [a,b]of E)if(!used.has(key(a,b))){ad[a].push(b);ad[b].push(a)}
   for(const v of V)if(fpid[v]<0){let j=v,p=-1,t=Fp.length,z=[];do{z.push(j);fpid[j]=t;const nx=ad[j].find(y=>y!==p);p=j;j=nx;bad.set(key(j,p),j)}while(j!==v);
     Fp.push(z)}
   H.push({h,used,bad,Fp,fpid});
   return;
  }
  for(const y of A[x])if(!(M>>y&1)){q.push(y);rec(y,M|1<<y);q.pop()}
 }
 rec(0,1);
 const planted=H.findIndex(h=>h.h.every((x,i)=>x===i));
 if(planted<0)throw Error("no plant");
 H.splice(planted,1);if(cap){const e=key(...cap);for(let i=H.length-1;i>=0;i--)if(!H[i].used.has(e))H.splice(i,1);}

 function mask(K){return B.reduce((a,[x,y],i)=>K.used.has(key(x,y))?a|1<<i:a,0)}
 function coherent(K){
  const adj=[...F,...K.Fp].map(()=>[]);
  for(const [x,y]of B)if(!K.used.has(key(x,y))){
   const j=img[x],l=F.length+K.fpid[x],p=+(K.bad.get(key(x,y))!==y);
   adj[j].push([l,p]);adj[l].push([j,p])
  }
  let o=adj.map(()=>-1);
  for(let j=0;j<o.length;j++)if(o[j]<0){let q=[j];o[j]=0;for(let i=0;i<q.length;i++)for(const [a,b] of adj[q[i]]){
   const s=o[q[i]]^b;if(o[a]<0){o[a]=s;q.push(a)}else if(o[a]!==s)return false;
  }}
  return true;
 }
 const l=H.map(K=>({K,mask:mask(K)}));
 const m=l.filter(u=>!l.some(v=>v.mask!==u.mask&&(v.mask&u.mask)===v.mask));
 return {total:l.length,allCoherent:l.filter(t=>coherent(t.K)).length,minimal:m.length,coherent:m.filter(t=>coherent(t.K)).length,min:m.map(t=>({K:t.K.h,m:t.mask,coherent:coherent(t.K)}))};
}

const F=[[3,10,2,9],[8,4,7,0,6,1,5]];
const report=classify(F),capReport=classify(F,[0,1]);
const ac=(x,m)=>{if(!x)throw Error(m)};
ac(report.total===77&&report.allCoherent===12&&report.minimal===17&&report.coherent===0,"uncapped fixture");
ac(capReport.total===35&&capReport.allCoherent===0&&capReport.minimal===12&&capReport.coherent===0,"capped fixture");
function sig(a){return[a.total,a.allCoherent,a.minimal,a.coherent]}
function literalRow(){
 const n=11,V=[...Array(n).keys()],cy=c=>c.map((a,i)=>[a,c[(i+1)%c.length]]),red=cy(V),blue=F.flatMap(cy),key=(x,y)=>Math.min(x,y)*n+Math.max(x,y), E=red.concat(blue);
 const s=10,r=9,w=3,kill=blue.filter(([u,v])=>key(u,v)!==key(9,2)&&key(u,v)!==key(9,3));
 const sr=key(s,r),sw=key(s,w),cut=new Set([sr,...kill.map(p=>key(...p))]);
 const K=E.filter(p=>!cut.has(key(...p))).concat([[11,12],[11,r],[11,w]],kill.map(([x,y])=>[12,y]));
 const N=n+2,D=[...Array(N).keys()],A=D.map(v=>[]);
 for(const [a,b] of K){A[a].push(b);A[b].push(a)}
 const d=D.map(v=>v===s||v===12?1:2),rm=A.map(x=>x.length),T=[];
 function tree(c){const q=[0],Z=new Set(q);for(let i=0;i<q.length;i++)for(let j=0;j<K.length;j++){if(T[j]!==c)continue;let [a,b]=K[j];let w=a===q[i]?b:b===q[i]?a:-1;if(w>=0&&!Z.has(w)){Z.add(w);q.push(w)}}return q.length===N;}
 let good=0,bad=0;
 function go(i){if(i===K.length){if(tree(0)&&tree(1)){if(T[K.length-3-kill.length])good++;else bad++;}return}
  const [x,y]=K[i];rm[x]--;rm[y]--;for(const c of [0,1]){d[x]-=c;d[y]-=c;if(d[x]>=0&&d[y]>=0&&d[x]<=rm[x]&&d[y]<=rm[y]){T[i]=c;go(i+1)}d[x]+=c;d[y]+=c;}rm[x]++;rm[y]++;
 }
 go(0);ac(good===2,"not isolated alternate");return {good,bad,cut:kill};
}
console.log({base:sig(report),fixedCap:sig(capReport),supports:report.min.map(t=>t.m),literal:literalRow()});
