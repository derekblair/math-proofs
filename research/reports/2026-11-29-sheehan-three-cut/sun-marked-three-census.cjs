'use strict';
// Exact quotient-cycle-space census. Searches for a retained ring triple with no alternate.
function canonical(a){
 const n=a.length, z=new Uint8Array(n/3);
 for(let s=0;s<n;s++)for(const dir of [1,-1]){
  if(s===0&&dir===1)continue;
  z.fill(0);let k=0,j=s;
  for(let i=0;i<n;i++,j=(j+dir+n)%n){
   const x=a[j];if(!z[x])z[x]=++k;const b=z[x]-1;if(b<a[i])return false;if(b>a[i])break;
  }
 }return true;
}
function markFit(w,protect=0,k=3){
 const n=w.length,m=n/3,bit=(1<<n)-1,f=Array(m).fill(0),q=Array.from({length:m},()=>[]);w.forEach((x,j)=>f[x]|=1<<j);
 for(let j=0;j<n;j++){let a=w[j],b=w[(j+1)%n];q[a].push([b,j]);q[b].push([a,j]);}
 const vis=new Uint8Array(m),path=new Int32Array(m),used=new Uint8Array(n),E=[];
 function span(a){vis[a]=1;for(const [b,j] of q[a])if(!vis[b]){used[j]=1;path[b]=path[a]^(1<<j);span(b);}}
 span(0);for(let j=0;j<n;j++)if(!used[j])E.push((1<<j)^path[w[j]]^path[w[(j+1)%n]]);
 const sites=f.map(s=>Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1));const dom=[],fs=new Set(),seen=new Set();let examined=0,x=0, alive=k>=0?[]:null;
 const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
 if(alive) {function dfs(i,t,M){if(t===0){alive.push(M);return;}for(;i<=n-t;i++)dfs(i+1,t-1,M|(1<<i));}dfs(0,k,0);}
 function check(x){
  if(!x||(x&protect)||seen.has(x))return false;seen.add(x);examined++;
  const y=(x<<1&bit)|(x>>>(n-1)),omit=x&y,sp=x^y;
  if(omit&((omit<<1)|(omit>>>(n-1))))return false;
  let act=0;for(let a=0;a<m;a++)if(sp&f[a])act++;else if(omit&f[a])return false;
  let fst=31-Math.clz32(~omit&bit),i=fst,prev=-1,j=0,len=n-pop(omit)+act;
  do{let a;if(i>=n){a=sites[i-n].find(t=>t!==prev&&sp>>t&1);}else{const u=(i+n-1)%n,v=(i+1)%n;if(!(x>>i&1)&&v!==prev)a=v;else if(!(x>>u&1)&&u!==prev)a=u;else a=n+w[i];}
   prev=i;i=a;j++;
  }while(i!==fst&&j<=len);
  if(i!==fst||j!==len)return false;
  dom.push(x);if(alive){alive=alive.filter(z=>z&x);return alive.length===0;}return true;
 }
 for(let i=0;i<n;i++)if(w[i]===w[(i+1)%n]&&check(1<<i))return {dom,alive,examined};
 for(let i=0;i<n;i++)for(let j=i+2;j<n;j++){
  if((w[i]===w[j]&&w[(i+1)%n]===w[(j+1)%n])&&check((1<<i)|(1<<j)))return {dom,alive,examined};
  if(j===i+1||j===n-1&&i===0)continue;
 }
 for(let t=1;t<1<<E.length;t++){x^=E[31-Math.clz32(t&-t)];if(check(x))return {dom,alive,examined};}
 return {dom,alive,examined};
}
function census(m){
 const a=[],n=m*3,left=new Uint8Array(m).fill(3);
 let words=0, uniq=0,examined=0,maximum=0,hard=null, bad=null,minIfHard=1e9, marked=[];
 function f(mx){
  if(a.length===n){words++;if(!canonical(a))return;uniq++;
    const t=markFit(a);examined+=t.examined;
    if(t.examined>maximum){maximum=t.examined;hard=a.slice();}
    if(t.alive.length&&!bad)bad={w:a.slice(),...t};
   return;
  }
  for(let j=0;j<Math.min(m,mx+2);j++)if(left[j]){a.push(j);left[j]--;f(Math.max(mx,j));left[j]++;a.pop();}
 }
 f(-1);return {m,words,uniq,examined,maximum,hard,bad};
}
const out=[1,2,3,4,5].map(census);
if(!out[0].bad||out.slice(1).some(x=>x.bad)||out[4].words!==1401400||out[4].uniq!==47283)throw Error('census differs');
console.log(JSON.stringify(out));
