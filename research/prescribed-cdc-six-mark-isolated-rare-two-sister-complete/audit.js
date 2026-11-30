
"use strict";
const C=(xs)=>xs.join(',');
function literal(s){
 const R=Array(9).fill(0),cut=Array(4).fill(4),h=s.length;
 function expand(a,b,i,x){
  if(i===h){R[(a-1)*3+b-1]|=1<<x;return}
  for(let c=1;c<=3;c++)if(c!==b)expand(a,c,i+1,x^((b^c)*Number(s[i])));
 }
 for(let a=1;a<=3;a++)expand(a,a,0,0);
 for(let p=0;p<2;p++)for(let q=0;q<2;q++)for(let u=0;u<1<<h;u++){
  let v=p,cost=0;
  for(let j=0;j<h;j++){const z=(u>>j)&1;cost+=(v!==z)+(z!==Number(s[j]));v=z;}
  cut[2*p+q]=Math.min(cut[2*p+q],cost+(v!==q));
 }
 return {R,cut,W:s};
}
const k=p=>C([...p.R,...p.cut]);
const empty=literal(''),pool=[empty],memo=new Map([[k(empty),empty]]);
for(let i=0;i<pool.length;i++)for(const a of ['1','0']){
 const x=literal(a+pool[i].W),v=k(x);
 if(!memo.has(v)){memo.set(v,x);pool.push(x);}
}
function end(p){
 const r=[];
 for(let i=0;i<3;i++)r[i]=p.R[3*i]|p.R[3*i+1]|p.R[3*i+2];
 return {r,cut:[p.cut[0],p.cut[2]],W:p.W};
}
const endmap=new Map();
for(const p of pool){
 const E=end(p);
 if(E.r.some(x=>x!==15))endmap.set(C([...E.r,...E.cut]),E);
}
const ends=[...endmap.values()];
function properSubset(q,p){
 let strict=false;
 for(let i=0;i<9;i++){
  if(q.R[i]&~p.R[i])return false;
  if(q.R[i]!==p.R[i])strict=true;
 }
 for(let i=0;i<4;i++){
  if(q.cut[i]<p.cut[i])return false;
  if(q.cut[i]!==p.cut[i])strict=true;
 }
 return strict;
}
const raw=pool.filter(p=>p.W.length>0);
const keep=raw.filter(p=>p.R.some(x=>x!==15)&&!raw.some(q=>properSubset(q,p)));
const by=[[],keep.filter(p=>p.W.length===1),keep.filter(p=>p.W.length>1)];
if(pool.length!==42||keep.length!==21||ends.length!==4)throw Error("profile coverage");

const tags=[[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]];
const intact=[2,3,4,5,8,9];
let rankControls=0;
function spans(H){
 let v=[0];
 for(let i=0;i<10;i++){
  const [a,b]=tags[i],s=((H[i]<<(2*a))^(H[i]<<(2*b)))&255;
  if(v.includes(s))continue;
  v=v.concat(v.map(x=>x^s));
 }
 return v.length===256;
}
function universal(w){
 const C=[0,0,0,0];
 for(const x of w)C[x]++;
 let m=Math.max(...C);if(m>3)return false;
 return C[1]&&C[2]&&C[3]||m===3;
}
for(let x=0;x<729;x++){
 const obs=Array.from({length:6},(_,i)=>Math.floor(x/3**i)%3+1);
 if(!universal(obs))continue;
 const H=Array(10);intact.forEach((j,i)=>H[j]=obs[i]);
 for(let a=1;a<=3;a++)for(let b=1;b<=3;b++){
  let ok=false;
  for(let c=1;c<=3;c++)if(c!==a)for(let d=1;d<=3;d++)if(d!==b){
   H[0]=c;H[7]=c^a;H[1]=d;H[6]=d^b;
   if(spans(H))ok=true;
  }
  if(!ok)throw Error("universal rank");
 }
 rankControls++;
}
if(rankControls!==510)throw Error("rank control coverage");

const times=(a,b)=>{
 let c=0;
 for(const i of [0,1,2,3])if(a&(1<<i))
  for(const j of [0,1,2,3])if(b&(1<<j))c|=1<<(i^j);
 return c;
};
const xt=Array.from({length:256},(_,i)=>times(i>>4,i&15));
const mul=(x,y)=>xt[(x<<4)|y];
function goodCut(p,L,R){
 let v=[R.cut[0]+p[10].cut[0],R.cut[1]+p[10].cut[2]];
 for(let i=4;i>=0;i--){
  const w=p[i].cut,t=p[i+5].cut;
  v=[t[0]+Math.min(w[0]+v[0],w[1]+v[1]),t[2]+Math.min(w[2]+v[0],w[3]+v[1])];
 }
 return Math.min(v[0]+L.cut[0],v[1]+L.cut[1])>=4;
}
let shapes=0,checks=0,robust=0;
const T=Array(11).fill(0),P=Array(11).fill(empty),S=[];
function trials(T,S){
 const all=[],w=Array(6),v=Array(11);
 function allowed(a,b,t){return t===2||(t===1)===(a!==b)}
 function visit(i,r){
  for(let l=1;l<=3;l++)if(l!==r){
   const o=l^r;
   for(let z=1;z<=3;z++)if(allowed(z,o,T[5+i])){
    w[i]=z;v[5+i]=3*(o-1)+z-1;
    if(i===0){if(universal(w))all.push([l-1,...S.map(j=>v[j])]);}
    else for(let s=1;s<=3;s++)if(allowed(s,l,T[i-1])){
     v[i-1]=3*(s-1)+l-1;visit(i-1,s);
    }
   }
  }
 }
 visit(5,1);
 return all;
}
function shape(){
 shapes++;
 const a=trials(T,S);
 function test(d){
  if(d<S.length){const j=S[d];for(const p of by[T[j]]){P[j]=p;test(d+1)}return;}
  const V=S.map(j=>P[j].R),m=V.length;
  for(const F of ends)for(const E of ends){
   checks++;
   if(!goodCut(P,E,F))continue;
   robust++;
   let hit=false;
   for(const b of a){
    let z=mul(E.r[b[0]],F.r[0]);
    if(m>=1)z=mul(z,V[0][b[1]]);
    if(m>=2)z=mul(z,V[1][b[2]]);
    if(m>=3)z=mul(z,V[2][b[3]]);
    if(z&1){hit=true;break}
   }
   if(!hit)throw Error("joint failure ["+C(S)+"] "+C(P.map(p=>p.W))+" "+E.W+" "+F.W);
  }
 }
 test(0);
}
function next(i){
 shape();if(S.length===3)return;
 for(let j=i;j>=0;j--){
  S.push(j);
  for(const t of [2,1]){T[j]=t;next(j-1)}
  T[j]=0;P[j]=empty;S.pop();
 }
}
next(10);
if(shapes!==1563||checks!==24840832||robust!==24065292)throw Error("joint search coverage");
const sha=x=>require('node:crypto').createHash('sha256').update(x.join('\n')).digest('hex');
const families=[pool.map(k).sort(),keep.map(k).sort(),ends.map(e=>[...e.r,...e.cut].join(',')).sort()];
console.log(JSON.stringify({modelHashes:families.map(sha),profiles:pool.length,ends:ends.length,positive:keep.length,rankControls,shapes,checks,robust,failures:0}));
