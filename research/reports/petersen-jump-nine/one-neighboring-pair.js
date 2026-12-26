"use strict";

function literal(k,A,events) {
 const w=k+1,L=(Math.floor(events.at(-1)[0]/w)+1)*w,n=2*L;
 const channels=Array.from({length:n+2*w},()=>[]),q=A.slice(),m=new Map(events);
 if(m.size!==events.length)throw Error("duplicate event");
 const e=(a,b)=>{channels[a].push(b);channels[b].push(a)};
 for(let j=0;j<w;j++)if(A[j])e(n+j,j?2*j-1:0);
 for(let j=0;j<L;j++){
  const a=j%w,b=(a+1)%w,x=q[a],y=q[b],at=m.get(j);
  let out=y,inner=x,spoke=+(x+y===1);
  if(at==="C"){if(x||y)return null;spoke=out=inner=1;}
  else if(at==="X"){if(!x||!y)return null;spoke=1;out=inner=0;}
  else if(!x&&!y)return null;
  if(spoke)e(2*j,2*j+1);
  if(out)e(2*j,j+1<L?2*j+2:n+w);
  if(inner)e(2*j+1,j+k<L?2*(j+k)+1:n+w+1+j+k-L);
  q[a]=inner;q[b]=out;
 }
 if(channels.slice(0,n).some(r=>r.length!==2))throw Error("wrong interior degree");
 const p=Array(w).fill(-1),seen=new Set;
 for(let j=0;j<w;j++){
  if(channels[n+j].length!==A[j]||channels[n+w+j].length!==q[j])throw Error("wrong boundary degree");
  if(!A[j])continue;
  let prev=-1,v=n+j;
  do{
   if(seen.has(v))return null;
   seen.add(v);
   const t=channels[v].find(x=>x!==prev);if(t===undefined)return null;
   prev=v;v=t;
  }while(v<n);
  if(v<n+w||seen.has(v))return null;
  seen.add(v);p[j]=v-n-w;
 }
 if(seen.size!==n+A.filter(Boolean).length+q.filter(Boolean).length)return null;
 return {target:q,rail:p,width:L};
}

function pump(k,A){
 const w=k+1;
 const pair=A.flatMap((x,i)=>!x&&!A[(i+1)%w]?[i]:[]);
 if(pair.length!==1)throw Error("expected a single neighboring-zero pair");
 const d=pair[0];let left=0,right=0;
 while(A[(d+w-1-left)%w])left++;
 while(A[(d+2+right)%w])right++;
 const full=A.filter(x=>!x).length===2;
 let steps;
 if(full||left!==right){
  const p=full?1:1+Math.min(left,right);
  steps=[literal(k,A,[[d,"C"],[d+p*w,"X"]])];
 } else if(left===1) {
  const events=[[d,"C"],[d+w-1,"X"],[d+2*w-2,"C"],[d+3*w-2,"X"],[d+3*w-1,"C"],[d+3*w,"X"]];
  steps=[literal(k,A,events)];
 } else {
  function move(source,s,t){
   const first=t+(t<=s?w:0);
   for(let p=0;p<left+right+2;p++){
    const answer=literal(k,source,[[s,"C"],[first+p*w,"X"]]);
    if(answer)return answer;
   }
   throw Error("defect relocation failed");
  }
  const e=(d+1)%w,ab=move(A,d,e);
  steps=[ab,move(ab.target,e,d)];
 }
 if(steps.some(s=>s===null)||steps.at(-1).target.some((x,i)=>x!==A[i]))throw Error("cannot return to input support");
 const p=steps.map(s=>s.rail).reduce((a,b)=>a.map(x=>x<0?-1:b[x]));
 const lengths=[],seen=new Set;
 for(let i=0;i<w;i++)if(A[i]&&!seen.has(i)){
  let x=i,f=0;
  do{if(x<0||!A[x]||seen.has(x))throw Error("bad composed permutation");seen.add(x);x=p[x];f++;}while(x!==i);
  lengths.push(f);
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const order=lengths.reduce((o,t)=>o*BigInt(t)/gcd(o,BigInt(t)),1n);
 return {turnWidth:steps.reduce((s,x)=>s+x.width,0),order,case:full?"full":left!==right?"unequal":left===1?"lengthFour":"relocate"};
}

function run(){
 const counts={full:0,unequal:0,lengthFour:0,relocate:0};let maxWidth=0;
 function check(k,A){const r=pump(k,A);counts[r.case]++;maxWidth=Math.max(maxWidth,r.turnWidth);}
 for(let k=2;k<=17;k++)for(let m=0;m<(1<<(k+1));m++){
  const A=Array.from({length:k+1},(_,i)=>m>>i&1);
  if(A.filter((x,i)=>!x&&!A[(i+1)%A.length]).length===1)check(k,A);
 }
 let z=19870918;
 const rand=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return z>>>0};
 for(let k=18;k<=127;k++)for(let t=0;t<64;t++){
  const w=k+1,d=rand()%w,A=new Array(w).fill(1);
  A[d]=A[(d+1)%w]=0;
  for(let j=0;j<w;j++)if(A[(j+w-1)%w]&&A[(j+1)%w]&&(rand()&15)<t%16)A[j]=0;
  check(k,A);
 }
 console.log({counts,maxWidth,total:Object.values(counts).reduce((a,b)=>a+b,0)});
}
if(typeof module!=="undefined")module.exports={pump,literal,run};
if(typeof require!=="undefined"&&require.main===module)run();
