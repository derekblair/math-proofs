import assert from 'node:assert/strict';
let state=0x93bac111;
const rnd=(m)=>(state=(Math.imul(state,1664525)+1013904223)>>>0)%m;
const pop=m=>{let s=0;for(;m;m&=m-1)++s;return s};
function poset(n,type){
 const p=Array(n).fill(0);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++) if(type===0?j-i>=2:type===1?j-i>=3:j-i>1+rnd(5)||rnd(5)===0) p[j]|=(1<<i)|p[i];
 return p;
}
function lit(p,a=0,b=p.length,cap=3e5) {
 const n=p.length, word=[], out=[], want=((1<<b)-1)^((1<<a)-1);
 function scan(m){if(out.length>cap)return;if(m===want){out.push(word.slice());return;}
 for(let j=a;j<b;j++)if(!(m>>j&1)&&!(p[j]&want&~m)){word.push(j);scan(m|1<<j);word.pop();}}
 scan(0);return out.length<=cap?out:null;
}
function dp(p,a,b,u,v){
 const mask=((1<<b)-1)^((1<<a)-1), memo=new Map();
 function f(m){if(m===mask)return [1,0]; if(memo.has(m))return memo.get(m);let c=0,h=0;
 for(let j=a;j<b;j++)if(!(m>>j&1)&&!(p[j]&mask&~m)){
 const [x,y]=f(m|1<<j); c+=x;h+=j===u&&!(m>>v&1)?x:y;
 }let r=[c,h];memo.set(m,r);return r;}
 return f(0);
}
function binom(n,k){let r=1;for(let j=1;j<=k;j++)r=r*(n-j+1)/j;return Math.round(r);}
let counts={graphs:0,orders:0,windows:0,displacement:0,conditionalFibers:0,images:0,strictWindow:0};
for(let z=0;z<168;z++){
 let n=z<8?14+z%7:5+rnd(10),type=z<8?0:(z%6===0?1:2),p=poset(n,type), L=lit(p);
 if(!L)continue;
 counts.graphs++;counts.orders+=L.length;
 const d=Array(n).fill(0);for(let j=0;j<n;j++) for(let i=0;i<j;i++) if(!(p[j]>>i&1)){d[i]++;d[j]++;} const D=Math.max(...d);
 if(!D)continue;
 for(const w of L)for(let k=0;k<n;k++){
 const v=w[k];assert(Math.abs(v-k)<=d[v]);counts.displacement++;
 }
 const C=binom(2*D,D);
 for(let k=D;k<=n-D;k++){
 const map=new Map(),images=new Map();
 for(const w of L){
 const outer=w.slice(0,k-D).join(',')+'/'+w.slice(k+D).join(',');
 const is=w.slice(0,k).every(i=>i<k);
 const old=map.get(outer)||[0,0];old[0]++;old[1]+=is;map.set(outer,old);
 const u=w.filter(i=>i<k).concat(w.filter(i=>i>=k));
 assert.equal(u.slice(0,k-D).join(',')+'/'+u.slice(k+D).join(','),outer);
 let m=0;for(const v of u){assert.equal(p[v]&~m,0);m|=1<<v;}
 const key=u.join(',');images.set(key,1+(images.get(key)||0));
 }
 for(const [c,h] of map.values()){assert(c<=C*h);counts.conditionalFibers++;}
 for(const c of images.values()){assert(c<=C);counts.images++;}
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) if(!(p[j]>>i&1)){
 assert(j-i<=2*D-1);
 const h=L.filter(w=>w.indexOf(i)<w.indexOf(j)).length;
 assert.deepEqual(dp(p,0,n,i,j),[L.length,h]);
 for(let t=1;t<=2;t++){
 const a=Math.max(0,i-(t+2)*D),b=Math.min(n,j+1+(t+2)*D);
 if(a!==0||b!==n)counts.strictWindow++;
 const [T,H]=dp(p,a,b,i,j);
 const num=2n*BigInt(C-1)**BigInt(t), den=BigInt(C)**BigInt(t);
 assert(BigInt(Math.abs(L.length*H-h*T))*den<=num*BigInt(T)*BigInt(L.length));
 counts.windows++;
 }}
}
console.log(JSON.stringify(counts));