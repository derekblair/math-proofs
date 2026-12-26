import assert from "node:assert/strict";
function enumerate(p,visit){
 const n=p.length,full=(1<<n)-1,w=Array(n);
 function f(m,k){
  if(m===full){visit(w);return;}
  for(let v=0;v<n;v++)if(!(m>>v&1)&&!(p[v]&~m)){w[k]=v;f(m|1<<v,k+1);}
 }
 f(0,0);
}
function evaluate(p){
 const n=p.length;
 const pairs=[];
 for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(!(p[j]>>i&1))pairs.push([i,j]);
 if(!pairs.length)return {ports:0,pairs:0,chains:1,ex:0,zeros:0,osc:0,asym:0,f1:null,f2:null,universal:0};
 const left=p.flatMap((v,i)=>v===0?[i]:[]), right=p.flatMap((_,i)=>p.some(v=>v>>i&1)?[]:[i]);
 const table=new Int32Array(n*n*(pairs.length+1)),pos=Array(n);
 let ex=0;
 enumerate(p,w=>{
  ex++;for(let j=0;j<n;j++)pos[w[j]]=j;
  const k=(w[0]*n+w.at(-1))*(pairs.length+1);table[k]++;
  for(let b=0;b<pairs.length;b++)if(pos[pairs[b][0]]<pos[pairs[b][1]])table[k+b+1]++;
 });
 let ports=0,zeros=0,osc=0,asym=0,f1=null,f2=null,universal=0;
 for(const a of left)for(const b of right)if(a!==b){
  ports++;let all=[];
  for(let s=1;s<=2;s++)for(let h=0;h<pairs.length;h++){
   const t=[0,0,0,0]; const l=[0,0,0,0],den=[0,0,0,0];
   for(const x of left)for(const y of right){
     const k=(x*n+y)*(pairs.length+1),c=table[k],d=table[k+h+1],v=3*d-s*c;
     t[0]+=v;l[0]+=d;den[0]+=c;
     if(x===a){t[1]+=v;l[1]+=d;den[1]+=c;}
     if(y===b){t[2]+=v;l[2]+=d;den[2]+=c;}
     if(x===a&&y===b){t[3]+=v;l[3]+=d;den[3]+=c;}
   }
   const [A,B,C,D]=t;
   if(A+D===0&&B+C-D===0){
    zeros++;
    if(B===C&&D===0){universal++;continue;}
    const u={n,p:p.slice(),a,b,pair:pairs[h],s,t,l,den,all};
    if(D){osc++;if(!f1)f1={...u};}
    else {asym++;if(!f2)f2={...u};}
   }
   all.push({s,h,t});
  }
 }
 return {ports,pairs:ports*pairs.length,chains:0,ex,zeros,osc,asym,f1,f2,universal};
}
const argv=process.argv.slice(2);
const hi=+(argv.find(x=>/^[0-9]+$/.test(x))??7);
for(let n=2;n<=hi;n++){
 const sm={posets:0,ports:0,pairs:0,chains:0,ex:0,zeros:0,osc:0,asym:0,universal:0};
 let first=null,asymmetric=null;
 const p=[0];
 function f(){
  const j=p.length;
  if(j===n){
   sm.posets++;const r=evaluate(p);
   for(const k in sm)if(k!=="posets")sm[k]+=r[k];
   first??=r.f1;asymmetric??=r.f2;return;
  }
  for(let m=0;m<1<<j;m++){
   let ok=true;
   for(let i=0;i<j;i++)if(m>>i&1&&p[i]&~m){ok=false;break;}
   if(ok){p.push(m);f();p.pop();}
  }
 }
 f();console.log(JSON.stringify({n,sm,first:first?{...first,all:undefined}:null,asymmetric:asymmetric?{...asymmetric,all:undefined}:null}));
}
