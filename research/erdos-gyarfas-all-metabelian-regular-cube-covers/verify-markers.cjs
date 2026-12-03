'use strict';
const fs=require('node:fs');
const {field,aff,range}=require('./field.cjs');
const p=+process.argv[2],d=+process.argv[3],q=+process.argv[4],rho=+process.argv[5],F=field(p,d);
const {K,R,dec,ang,mul,inv}=aff(q,rho,F);
const assert=require('node:assert/strict'),path=require('node:path');
const {verify}=require('./verify-certificate.cjs');
const inputs=JSON.parse(fs.readFileSync(0,'utf8'));
const H=inputs.pairs.filter(z=>q!==2||z[0]==='theta');
const Bad=new Set(inputs.obstruction.map(z=>z.join()));
const gcd=(a,b)=>b?gcd(b,a%b):a, W=range(F.N);
const invF=W.map(a=>a?W.find(x=>F.prod(x,a)===1):0);
const sum=(a,b)=>F.add(a,b),neg=x=>F.neg(x),sub=(a,b)=>sum(a,neg(b)),prod=(a,b)=>F.prod(a,b);
const E0=[];for(let a=0;a<8;a++)for(let k=0;k<3;k++){const b=a^(1<<k);if(a<b)E0.push([a,b]);}
const Tree=new Set(['0,1','0,2','0,4','1,3','1,5','2,6','3,7']),chords=E0.filter(e=>!Tree.has(e.join()));
const T=Array.from({length:8},()=>[]);for(const str of Tree){const [a,b]=str.split(',').map(Number);T[a].push(b);T[b].push(a);}
const coordinatePerms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const maps=coordinatePerms.flatMap(it=>range(8).map(w=>range(8).map(v=>it.reduce((n,b,i)=>n+((v>>i&1)<<b),0)^w)));
const matrix=A=>{
 const D=Array.from({length:8},()=>Array(8).fill(0));
 for(let i=0;i<5;i++){const [a,b]=chords[i];D[a][b]=A[i];D[b][a]=inv(A[i]);}
 return D;
};
function norm(A){
 const x=A.find(g=>ang(g)),y=A.find(g=>mul(x,g)!==mul(g,x));
 const sh=(z,c)=>sum(dec(z),prod(sub(1,K[ang(z)]),c));
 const c=prod(neg(dec(x)),invF[sub(1,K[ang(x)])]),w=invF[sh(y,c)];
 return A.map(z=>q*prod(w,sh(z,c))+ang(z));
}
function cmp(A,B){for(let i=0;i<5;i++)if(A[i]!==B[i])return A[i]-B[i];return 0;}
function canonical(A){
 const D=matrix(A);
 for(const h of maps){
   const V=Array(8).fill(null);V[0]=0;const S=[0];
   for(const a of S)for(const b of T[a])if(V[b]===null){V[b]=mul(V[a],D[h[a]][h[b]]);S.push(b);}
   const B=chords.map(([a,b])=>mul(mul(V[a],D[h[a]][h[b]]),inv(V[b])));
   if(cmp(A,norm(B))>0)return false;
 }
 return true;
}
const Wd=[];
{
 const M=new Map();
 function id(w){const s=w.join(',');if(!M.has(s))M.set(s,[M.size,w]);return M.get(s)[0];}
 for(const [h,a,b]of H)Wd.push([h,id(a),id(b)]);
 var words=[...M.values()].map(([i,w])=>w);
}
function angleOrder(x){return q/gcd(q,x);}
function good(h,a,b){
 if(!a)return false;
 const u0=gcd(q,a),n=q/gcd(u0,b),c=q/n;
 if(n===2)return q===2&&h==='theta'&&p===11&&b!==0;
 if(n<3)return false;
 for(let j=1;j<n;j++)if(gcd(j,n)===1&&u0*j%q===a){
    const s=range(n).find(k=>k*j*c%q===b);
    if(!Bad.has([h,n,u0/c,s,p,K[j*c]].join()))return true;
 }
 return false;
}
const goodTable=Object.fromEntries(['theta','b1'].map(h=>[h,range(q).map(a=>range(q).map(b=>{
 const ia=(q-a)%q,ib=(q-b)%q;
 return good(h,a,b)||good(h,b,a)||good(h,ia,ib)||good(h,ib,ia)||h==='b1'&&(good(h,a,ib)||good(h,ib,a)||good(h,ia,b)||good(h,b,ia));
}))]));
function search(A){
   const c=A.findIndex(x=>x!==0);
   const coord=range(5).filter(i=>i!==c),row=Array(4).fill(null);
   const L=words.map(w=>{let a=0;const V=Array(5).fill(0);
      for(const j of w){
        const i=Math.abs(j)-1;
        if(j<0)a=(a+q-A[i])%q;
        V[i]=sum(V[i],j>0?K[a]:neg(K[a]));
        if(j>0)a=(a+A[i])%q;
      }
      return [a,V];
   });
   for(const [h,i,j]of Wd){
      const [a,x]=L[i],[b,y]=L[j];if(!goodTable[h][a][b])continue;
      const v=coord.map(i=>sub(prod(sub(1,K[b]),x[i]),prod(sub(1,K[a]),y[i])));
      for(let k=0;k<4;k++){
        if(!v[k])continue;
        if(row[k]){const a=v[k];for(let i=k;i<4;i++)v[i]=sub(v[i],prod(a,row[k][i]));}
        else{const a=invF[v[k]];for(let i=k;i<4;i++)v[i]=prod(a,v[i]);row[k]=v;break;}
      }
      if(row.every(Boolean))return;
   }
   nonzeroAngles++;
   const slots=range(4).filter(i=>!row[i]);
   for(let i=0;i<slots.length;i++){
    const v=Array(4).fill(0);v[slots[i]]=1;
    function digit(j){
      if(j<slots.length){for(let h of W){v[slots[j]]=h;digit(j+1);}return;}
      for(let k=3;k>=0;k--)if(row[k]){let x=0;for(let j=k+1;j<4;j++)x=sum(x,prod(row[k][j],v[j]));v[k]=neg(x);}
      const out=A.map((a,i)=>a+q*(i===c?0:v[coord.indexOf(i)]));
      const B=norm(out);
      if(canonical(B))remaining.set(B.join(),B);
    }
    digit(i+1);
   }
}
const remaining=new Map();let nonzeroAngles=0;
const A=Array(5);
const options=range(q).filter(x=>!(p===13&&q===12)||angleOrder(x)<=4);
function choose(i){if(i===5){if(A.reduce((h,x)=>gcd(h,x),q)===1)search(A);return;}for(const a of (i===4?range(q):options)){A[i]=a;choose(i+1);}}
choose(0);
const markers=JSON.parse(fs.readFileSync(path.join(__dirname,'markers.json'),'utf8'));
const meta=markers.find(z=>z.field.every((v,i)=>v===[p,d,q,rho][i]));
assert(meta);
assert.equal(meta.count,remaining.size);
let verified=0;
for(const file of meta.chunks){
 for(const cert of JSON.parse(fs.readFileSync(path.join(__dirname,file),'utf8'))){
   const a=cert[0].join();
   assert(remaining.has(a),`Unexpected finite marker ${p} ${q} ${a}`);
   verify(cert,{R,mul,inv});
   remaining.delete(a);verified++;
 }
}
assert.equal(remaining.size,0);
console.log(`F_${F.N}, order ${q}: ${verified} exact residual markers`);
