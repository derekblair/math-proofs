'use strict';
function assert(p){if(!p)throw Error('exact control failed')}
const R=[[],["()"]];for(let n=2;n<=12;n++){const prev=R.flat().sort();const out=[];function rec(i,left,str){if(!left){out.push("("+str+")");return}for(let j=i;j<prev.length;j++){const q=prev[j],c=q.length/2;if(c<=left)rec(j,left-c,str+q);}}rec(0,n-1,"");R.push(out);}
const tree=(str)=>{let a=[],st=[];for(const c of str)if(c==='('){const v=a.length;a.push([]);if(st.length){const u=st.at(-1);a[v].push(u);a[u].push(v);}st.push(v);}else st.pop();return a};
const canon=(a,x,p=-1)=>"("+a[x].filter(u=>u!==p).map(u=>canon(a,u,x)).sort().join("")+")";
const mat=(a,x,p=-1,ban=-1)=>{const y=a[x].filter(u=>u!==p&&u!==ban).map(u=>mat(a,u,x,ban));const b=y.reduce((s,z)=>s+z[0],0);return [Math.max(b,...y.map(z=>b-z[0]+z[1]+1)),b];}
const del=(a,b)=>{let seen=new Set([b]),s=0;for(let u=0;u<a.length;u++)if(!seen.has(u)){s+=mat(a,u,-1,b)[0];const Q=[u];seen.add(u);for(const v of Q)for(const w of a[v])if(!seen.has(w)){seen.add(w);Q.push(w);}}return s;};
const det=(a,x,p=-1)=>{const y=a[x].filter(u=>u!==p).map(u=>det(a,u,x));const g=y.reduce((s,z)=>s*z[0],1n);return [4n*g-y.reduce((s,z,i)=>s+z[1]*y.reduce((f,w,j)=>f*(i===j?1n:w[0]),1n),0n),g];};
const U=Array.from({length:13},()=>[]);for(let n=5;n<=12;n++){const seen=new Set();for(const sr of R[n]){const a=tree(sr),p=a.map((_,i)=>canon(a,i)).sort()[0];if(seen.has(p))continue;seen.add(p);if(a.some(x=>x.length===n-1))continue;const m=mat(a,0)[0],k=a.filter((_,i)=>del(a,i)<m).length;U[n].push({p,m,k,d:String(det(a,0)[0]),a});}}


const E=41, MAX=2*E,T=39;
const pc=x=>x.toString(2).replace(/0/g,'').length;
const V=[...Array(128).keys()].sort((a,b)=>pc(a)-pc(b)||(a===b?0:((a&(a^b)&-(a^b))?-1:1)));
const H=[0],S=new Set();for(const x of V){S.add(x);for(let j=0;j<7;j++)S.add(x^(1<<j));H.push(S.size)}
const f=t=>H.findLastIndex(x=>x<=t), g=[0];for(let i=0;i<256;i++)g.push(g.at(-1)+pc(i));
const types=[[1,2,2,0]];
for(let e=2;e<=E;e++){
 const v=e+1;
 if(e<=28)types.push([e,v,1,Math.min(2*[0,0,1,3,6,10,15,21,20,21,25,30,36,34,39,45,48,44,41,39,36,36,31,27,24,18,12,6,0][e],8*(v-2))]); // Star (inc P3)
 if(e>=3)types.push([e,v,e===3?4:2,8*(v-4)]); // Other trees (P4 invertible)
 if(e===3)types.push([3,3,3,0]); // Triangle invertible whenever signs nonzero
 for(let v=4;v<=e;v++)if(e<=v*(v-1)/2){
 if(e===4&&v===4) types.push([e,v,0,4]); 
 else if(e===v){if(e%2)types.push([e,v,v,0]);else types.push([e,v,0,16]);types.push([e,v,1,8*(v-4)]);}
 else types.push([e,v,0,8*(v-2)]);
} // Remaining connected nontrees
}
const D=Array.from({length:E+1},()=>Array.from({length:MAX+1},()=>new Int16Array(T+1).fill(-1)));D[0][0][0]=0;
for(let e=0;e<E;e++)for(let v=0;v<=2*e;v++)for(let k=0;k<=T;k++)if(D[e][v][k]>=0){
 for(const [a,b,c,h] of types)if(e+a<=E&&k+c<=T){D[e+a][v+b][k+c]=Math.max(D[e+a][v+b][k+c],D[e][v][k]+h);}
}
function cap(s,k){return Math.max(...D[E][s].slice(0,k+1));}
let N=[], max=0;
for(let s=1;s<=MAX;s++)for(let t=1;t<=MAX;t++){const p=cap(s,f(t)),q=cap(t,f(s));if(p<0||q<0)continue;if(Math.max(8*s-p,8*t-q)>g[s+t])continue;N.push([s,t,p,q]);max=Math.max(max,s,t);}

const ans=[];
function root(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(x+n/x)/2n;if(z>=x)return x;x=z;}}
const required=[[54,0],[55,0],[56,1],[57,2],[58,3]];
for(const [o,expected] of required){
 const d=58, keep=[], maxf=f(o), minb=8*d-g[d+o], seq=[];
 function rec(j,e,v,k,h){
  if(e===E){if(v===d&&h>=minb)keep.push(seq.map(x=>types[x]));return;}
  if(v>d||v+2*(E-e)<d||k>maxf)return;
  const cc=Math.max(...D[E-e][d-v].slice(0,maxf-k+1));if(cc<0||h+cc<minb)return;
  for(let n=j;n<types.length;n++){const [a,b,c,w]=types[n];if(e+a>E||v+b>d||k+c>maxf)continue;seq.push(n);rec(n,e+a,v+b,k+c,h+w);seq.pop();}
 }
 rec(0,0,0,0,0);
 const ok=[];
 for(const ks of keep){
  const a=[],b=[];for(const row of ks){const [e,v,k]=row;if(v===e+1&&k===(e===1?2:1))a.push(row);else b.push(row);}
  assert(b.length<=1&&b.every(([e,v])=>v===e+1&&v>=5&&v<=12));
  for(const u of b.length?U[b[0][1]]:[{m:0,k:0,d:"1",p:""}]){
   const f=a.reduce((s,x)=>s+x[2],u.k), w=a.reduce((s,x)=>s+x[3],0)+(b.length?8*(b[0][1]-2*u.m):0);
   const v=a.reduce((s,[e])=>s*BigInt(16-e),BigInt(u.d));
   if(f>maxf||w<minb||root(v)**2n!==v)continue;
   assert(!b.length);
   const roster={};for(const [e] of a)roster[e]=(roster[e]??0)+1;
   assert(roster[7]===1);
   ok.push({roster,forced:f,bound:w,min_big_clean:Math.ceil((minb-w+42)/2)});
  }
 }
 assert(ok.length===expected);
 ans.push({o,maxf,minb,upperRosters:keep.length,ok});
}
assert(H[16]===51&&H[17]===53);
assert(ans[2].ok.every(x=>x.forced===19&&x.min_big_clean>=19));
assert(ans[3].ok.every(x=>x.forced===19&&x.min_big_clean>=19));
for(const [i,x] of ans[4].ok.entries())assert(x.min_big_clean===[16,18,20][i]);
const phi=[0,3,15,23,39,51,53,54,55,63,71,83,85,86,87,95,119], nbh=new Set();
for(const x of phi){nbh.add(x);for(let j=0;j<7;j++)nbh.add(x^(1<<j));}
assert(nbh.size===57&&JSON.stringify([...nbh].filter(x=>pc(x)===2))==='[3]');
const minima=[];
for(let r=1;r<=7;r++){
 let m=0;
 for(;m<=8;m++){
  let success=false;
  for(let a=1;a<=m;a++)for(let b=1;b<=m;b++)if(a+r*b===8){
   for(let overlap=Math.max(0,a+b-m);overlap<=Math.min(a,b);overlap++)if(overlap%2===1)success=true;
  }
  if(success)break;
 }
 minima.push(m);
}
assert(JSON.stringify(minima)==='[5,4,3,4,3,2,1]');
assert(ans[4].ok.every(x=>Object.entries(x.roster).some(([r,m])=>m<minima[+r-1])));
console.log(JSON.stringify({minima,rooted:R.map(x=>x.length),nonstar:U.map(x=>x.length),pairs:N.length,ans,H16:H[16],H17:H[17],relaxed58WitnessN:nbh.size}));
