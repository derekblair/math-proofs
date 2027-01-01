const assert=require('node:assert/strict'),fs=require('node:fs');
const L=fs.readFileSync(process.argv[2]||'CENSUS-LOW.log','utf8').trim().split('\n');
const data=JSON.parse(L.at(-1).slice('LOW_MIN '.length));
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], shape=[];
const shapeLine=L.find(x=>x.startsWith('canonical status words '));
for(const s of JSON.parse(shapeLine.slice(shapeLine.indexOf('[')))){
 const parts=s?s.split(',').map(q=>q.split(':').map(Number)):[];
 const p=parts.reduce((m,x)=>m+x[0],0),d=parts.reduce((m,x)=>m+x[1],0),b=parts.filter(x=>x[0]===1).length,a=2*parts.filter(x=>x[0]>1&&x[1]===x[0]-1).length;
 assert(2*b+a===2*p-2*d);
 shape.push([p,d,a,b]);
}
const simple=Array.from({length:4},(_,p)=>[p,0,0,p]);
const none=[[0,0,0,0]];
let dead=[],live=[],base=0;
for(const [k,rows] of Object.entries(data)){
 const e=[...k].map(Number),iH=[0,0,0,0],iL=[0,0,0,0],A=[0,0,0,0];
 let x=0,l=0;
 for(let j=0;j<6;j++){const [u,v]=E[j];if(e[j]){A[u]|=1<<v;A[v]|=1<<u;}if(e[j]===3){x++;for(const v of E[j])iH[v]++;}if(e[j]===1){l++;for(const v of E[j])iL[v]++;}}
 const opts=E.map(([a,b],j)=>e[j]?none:j===5?shape:simple);
 const selections=[];
 let pass=0, incumbent=0;
 const cap=(B)=>{
   if(!B)return 0;
   for(let i=0;i<4;i++)if((B>>i&1)&&(B&~((1<<i)|A[i])))return 2;
   return 1;
 };
 const sub=Array.from({length:15},(_,i)=>i+1);
 const CC=sub.map(S=>[cap(S),A.map(a=>cap(a&S)),E.map(([u,v])=>cap(A[u]&A[v]&S))]);
 function test(Demand,h,C,P,budget){
   const Q=h.reduce((u,v)=>u+v,0);
   if(Q%2||Q/2>budget||4+P+Q>29)return;
   incumbent++;
   const bounds=CC.map(([rC, qC, pC],si)=>{
    const S=si+1,k=Demand.reduce((u,v,i)=>u+((S>>i&1)?v:0),0);
    let avail=0;
    for(let i=0;i<4;i++)avail+=h[i]*qC[i];
    for(let j=0;j<6;j++)if(pC[j])avail+=C[j][2]+C[j][3]*pC[j];
    return [k-avail,rC];
   });
   const bound=budget-Q/2,room=Math.min(bound,25-P-Q);
   for(let R=0;R<=room;R++){
    const s=bound-R;
    if(bounds.every(([needed,rC])=>needed<=R*rC+s)){pass++;return;}
   }
 }
 function pick(j,h,d,P,Demand){
   if(j===E.length){test(Demand,h,selections,P,x+d-l);return;}
   const [u,v]=E[j];
   for(const z of opts[j]){const [p,a]=z;if(p<=h[u]&&p<=h[v]){
    const w=h.slice();w[u]-=p;w[v]-=p;selections.push(z);pick(j+1,w,d+a,P+p,Demand);selections.pop();
   }}
 }
 for(const [a,A] of Object.entries(rows[0]))for(const [b,B] of Object.entries(rows[1]))for(const [c,C] of Object.entries(rows[2]))for(const [f,F] of Object.entries(rows[3])){
  const H=[a,b,c,f].map((z,i)=>Number(z)-iH[i]);if(Math.min(...H)<0)continue;
  const D=[A,B,C,F].map((z,i)=>z-iL[i]);assert(Math.min(...D)>=0);
  pick(0,H,0,0,D);
 }
 if(incumbent)base++;
 (pass?live:dead).push([k,pass,incumbent]);
}
console.log(JSON.stringify({chartOK:Object.keys(data).length,incidenceLive:base,hallNewDead:base-live.length,hallLive:live.length,independentCase:live.find(x=>x[0]==='000000'),additionalWords:dead.filter(x=>x[2]).map(x=>x[0])}));
