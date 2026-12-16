"use strict";
function matchableInterval(F,n){
 for(let x=0;x<n;x++)for(let len=4;len<=n;len+=2){
  let yes=true;
  for(const f of F){
   let off=-1;for(let i=0;i<f.length;i++)if((f[i]-x+n)%n>=len){off=i;break;}
   if(off<0){if(f.length%2){yes=false;break;}continue;}
   let run=0;for(let j=1;j<=f.length;j++){if((f[(off+j)%f.length]-x+n)%n<len)run++;else{if(run%2){yes=false;break;}run=0;}}
   if(!yes)break;
  }
  if(yes)return true;
 }
 return false;
}
function enumerate(parts){
 const n=parts.reduce((a,b)=>a+b,0), full=(1<<n)-1, e=Array.from({length:n},(_,i)=>full^(1<<i|1<<((i+1)%n)|1<<((i+n-1)%n)));
 let count=0,fail=0,first,fs=[];
 function visit(left,rem) {
  if(left===0){count++;if(!matchableInterval(fs,n)){fail++;if(!first)first=fs.map(x=>x.slice());}return;}
  const start=31-Math.clz32(left&-left);
  const lengths=[...new Set(rem)];
  for(const target of lengths){
   const idx=rem.indexOf(target),next=rem.slice(0,idx).concat(rem.slice(idx+1));
   let path=[start];
   function trail(last,rest) {
    if(path.length===target){
     if(path[1]<last&&(e[last]>>start&1)){fs.push(path.slice());visit(rest,next);fs.pop();}return;
    }
    let poss=rest&e[last];while(poss){
     const x=poss&-poss,v=31-Math.clz32(x);poss^=x;
     path.push(v);trail(v,rest^x);path.pop();
    }
   }
   trail(start,left^(1<<start));
  }
 }
 visit(full,parts);return {parts,n,count,fail,first};
}
function make(l){
 const n=4*l;
 const ev=(j)=>2*j, od=j=>2*((j+2*l)%(2*l))+1;
 const A=j=>od(j+1),B=j=>od(l+1+j);
 const a=Array.from({length:l},(_,j)=>ev(j)),b=Array.from({length:l},(_,j)=>ev(l+j));
 let r=[];for(let j=0;j<l-2;j++)r.push(A(j),B(j));
 r.push(A(l-2),B(l-1),A(l-1),B(l-2));return [a,b,r];
}

function switchedCycle(n,s,F) {
 const E=Array.from({length:n},()=>[]);
 function add(u,v){E[u].push(v);E[v].push(u)}
 for(let i=0;i<n;i++){if(i!==0&&i!==2*s-2)add(i,(i+1)%n);}
 add(0,2*s-2);add(1,2*s-1);
 for(const [u,v] of [[0,2*s-2],[1,2*s-1]])if(!F.some(c=>c.some((x,i)=>x===u&&(c[(i+1)%c.length]===v||c[(i+c.length-1)%c.length]===v))))throw Error("Missing switch edge");
 if(E.some(r=>r.length!==2))throw Error("Switch degree");
 let u=0,prev=-1;const reached=new Set;
 do{if(reached.has(u))throw Error("Repeated vertex");reached.add(u);
  const v=E[u].find(w=>w!==prev);prev=u;u=v;
 }while(u!==0);
 if(reached.size!==n)throw Error("Switch not Hamiltonian");
}
function family(){
 let instances=0,intervals=0;
 for(let s=3;s<=97;s+=2){
  const F=make(s),n=s*4;
  if(F.flat().length!==n||new Set(F.flat()).size!==n||F.flat().some(x=>x<0||x>=n)||
     F.some(c=>c.some((u,i)=>(u+c[(i+1)%c.length])%2!==0)))throw Error("Bad factor");
  if(matchableInterval(F,n))throw Error("Matchable interval");
  if(F.some(c=>c.some((u,i)=>{const d=Math.abs(u-c[(i+1)%c.length]);return d===1||d===n-1;})))throw Error("Factor and C overlap");
  switchedCycle(n,s,F);
  intervals+=n*(n/2-2)+1; // even intervals length at least four, excluding duplicate full set
  instances++;
 }
 console.log({instances,intervals});
}
function exhaustive(){
 const cases=[[3,3],[3,5],[3,3,3],[3,7],[5,5],[3,3,4],[3,3,5],[3,9],[5,7],[3,3,6],[3,4,5],[3,3,3,3]];
 const all=cases.map(enumerate);
 const low=all.filter(x=>x.n<12),high=all.filter(x=>x.n===12);
 if(low.some(x=>x.fail)||low.reduce((s,x)=>s+x.count,0)!==10537||
    high.reduce((s,x)=>s+x.count,0)!==858407||high.reduce((s,x)=>s+x.fail,0)!==6||
    high.find(x=>String(x.parts)==="3,3,6")?.fail!==6)throw Error("Exhaustive totals");
 console.log(JSON.stringify(all,null,2));
}
family();
if(process.argv.includes("--exhaustive"))exhaustive();
