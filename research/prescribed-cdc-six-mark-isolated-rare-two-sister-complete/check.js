"use strict";
// Main exact rare-zero proof on at most three positive shafts.

const xor=(a,b)=>a^b;
const c0=[0,1,1,0];
function addP(P,x){
 const R=Array(9).fill(0);
 for(let a=1;a<4;a++)for(let b=1;b<4;b++)for(let c=1;c<4;c++)if(c!=b){
  let t=P.R[3*(a-1)+b-1], k=x*(c^b);for(let v=0;v<4;v++)if(t>>v&1)R[3*(a-1)+c-1]|=1<<(v^k);
 }
 const cut=Array(4).fill(4);
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)
  cut[2*a+b]=Math.min(cut[2*a+b],P.cut[2*a+c]+(c!==x)+(c!==b));
 return {R,cut,W:P.W+String(x)};
}
const init={R:[1,0,0,0,1,0,0,0,1],cut:c0,W:""};
const key=P=>[...P.R,...P.cut].join(",");
let m=new Map(),Q=[init];m.set(key(init),init);
for(let i=0;i<Q.length;i++)for(let x=0;x<2;x++){
 let z=addP(Q[i],x),K=key(z);if(!m.has(K)){m.set(K,z);Q.push(z);}
}

const xp=Array.from({length:16},(_,x)=>Array.from({length:16},(_,y)=>{
 let z=0;for(let i=0;i<4;i++)if(x>>i&1)for(let j=0;j<4;j++)if(y>>j&1)z|=1<<(i^j);return z;
}));
function dom(p,q){
 return p.R.every((r,i)=>(r&q.R[i])===q.R[i])&&p.cut.every((v,i)=>v<=q.cut[i]);
}
const whole=p=>p.R.every(r=>r===15);
const normal=Q.filter(p=>p.W.length&&!whole(p)&&!Q.some(q=>q!==p&&q.W.length&&dom(p,q)));
const tps=[[],normal.filter(p=>p.W.length===1),normal.filter(p=>p.W.length>=2)];
const end0=p=>({r:Array.from({length:3},(_,i)=>p.R[3*i]|p.R[3*i+1]|p.R[3*i+2]),cut:[p.cut[0],p.cut[2]],W:p.W});
const ends0=Q.map(end0).filter(p=>!p.r.every(x=>x===15));
const ends=[...new Map(ends0.map(p=>[[...p.r,...p.cut].join(),p])).values()];
function robust(P,E,F) {
 let a=E.cut[0]+P[5].cut[0],b=E.cut[1]+P[5].cut[2];
 for(let i=0;i<5;i++){
  const u=P[i].cut,t=P[6+i].cut;
  const A=Math.min(a+u[0],b+u[2])+t[0],B=Math.min(a+u[1],b+u[3])+t[2];
  a=A;b=B;
 }
 return Math.min(a+F.cut[0],b+F.cut[1])>=4;
}
const edges=(h,t)=>t===0?[h]:t===1?[1,2,3].filter(x=>x!==h):[1,2,3];
function trial(T,nonempty,all=false){
 const S=[],cnt=[0,0,0,0],c=Array(11),obs=Array(6);
 const f=(i,L)=>{
  for(let A=1;A<=3;A++)if(A!==L){
   const R=A^L;
   for(let w of edges(A,T[5+i])){
    c[5+i]=3*(A-1)+w-1;obs[i]=w;cnt[w]++;
    if(i===5){
     const s=cnt.slice(1).sort().join('');
     if(all||s==='123'||s==='222'||s==='033')S.push([R-1,...nonempty.map(j=>c[j]),...(all?obs:[])]);
    } else for(let N of edges(R,T[i])){
      c[i]=3*(R-1)+N-1;f(i+1,N);
    }
    cnt[w]--;
   }
  }
 }
 f(0,1);
 return S;
}
const T=Array(11).fill(0),P=Array(11).fill(init),nonempty=[];
let lists=0,rob=0,total=0,fail=0;
function scan(){
 const S=trial(T,nonempty),k=nonempty.length;
 const A=nonempty.map(i=>tps[T[i]]); const inds=nonempty.slice();
 lists++;
 function fill(i){
  if(i<k){for(let q of A[i]){P[inds[i]]=q;fill(i+1)}return;}
  const B=inds.map(j=>P[j].R);
  for(let E of ends) for(let F of ends){
   total++;if(!robust(P,E,F))continue;
   rob++;
   const h=E.r[0];
   let ok=false;
   for(let x of S){
    let z=xp[h][F.r[x[0]]];
    if(k>0)z=xp[z][B[0][x[1]]];
    if(k>1)z=xp[z][B[1][x[2]]];
    if(k>2)z=xp[z][B[2][x[3]]];
    if(z&1){ok=true;break;}
   }
   if(!ok){
    fail++;
    throw Error('joint witness missing: '+JSON.stringify([E.W,F.W,P.map(p=>p.W)]));
   }
  }
 }
 fill(0);
}
function support(i){
 scan();
 if(nonempty.length===3)return;
 for(let j=i;j<11;j++){
  nonempty.push(j);
  for(let t=1;t<=2;t++){T[j]=t;support(j+1);}
  T[j]=0;P[j]=init;nonempty.pop();
 }
}
support(0);
const sha=x=>require('node:crypto').createHash('sha256').update(x.join('\n')).digest('hex');
const families=[Q.map(key).sort(),normal.map(key).sort(),ends.map(e=>[...e.r,...e.cut].join(',')).sort()];
if(Q.length!==42||normal.length!==21||ends.length!==4||lists!==1563||
   total!==24840832||rob!==24065292||fail!==0)throw Error("main exhaustive coverage");
console.log(JSON.stringify({states:Q.length,types:normal.length,end:ends.length,lists,rob,total,fail,modelHashes:families.map(sha)}));

{

const E=[];for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)E.push([a,b]);
const selected=[0,7,1,6], intact=[2,3,4,5,8,9];
function rank(H){
 const r=Array(8).fill(0);
 for(let j=0;j<10;j++){
  const[a,b]=E[j]; let x=((H[j]<<(2*a))^(H[j]<<(2*b)))&255;
  while(x){let i=31-Math.clz32(x);if(r[i])x^=r[i];else{r[i]=x;break;}}
 }
 return r.filter(Boolean).length;
}
const bad=[];
for(let i=0;i<729;i++){
 let x=i,H=Array(10).fill(0);
 for(let j of intact){H[j]=x%3+1;x=Math.floor(x/3);}
 let ex=false;
 for(let a=1;a<4;a++)for(let b=1;b<4;b++){
  let ok=false;
  for(let c=1;c<4;c++)if(c!==a)for(let d=1;d<4;d++)if(d!==b){
   H[0]=c;H[7]=c^a;H[1]=d;H[6]=d^b;
   if(rank(H)===8)ok=true;
  }
  if(!ok)ex=true;
 }
 if(ex)bad.push(i);
}
const base=(i)=>{
 let d=[0,0,0];for(let j=0;j<6;j++,i=Math.floor(i/3))d[i%3]++;
 return d.sort().join('');
};
const hist={};for(let i=0;i<729;i++){const h=base(i);if(!hist[h])hist[h]=[0,0];hist[h][bad.includes(i)?0:1]++}
if(JSON.stringify(hist)!==JSON.stringify({"114":[12,78],"123":[0,360],"222":[0,90],"006":[3,0],"015":[36,0],"024":[12,78],"033":[0,60]})){
 for(const [h,w] of Object.entries({"114":[12,78],"123":[0,360],"222":[0,90],"006":[3,0],"015":[36,0],"024":[12,78],"033":[0,60]}))
  if(String(hist[h])!==String(w))throw Error("projected rank histogram "+h);
 if(Object.keys(hist).length!==7)throw Error("projected rank coverage");
}
console.log(JSON.stringify({projectedRank:hist,total:729,bad:bad.length}));

}
