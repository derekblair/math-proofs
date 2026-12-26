"use strict";
{
console.log("fixedEarlierPrefixSearch");
let seed=0xf3098ae;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function flow(A,B){let a=[...A],b=[...B],na=a.length,nb=b.length,N=na+nb+2,s=N-2,t=N-1,E=Array.from({length:N},()=>[]),SA=a.reduce((v,x)=>v+x[1],0),SB=b.reduce((v,x)=>v+x[1],0);function edge(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1])}for(let i=0;i<na;i++)edge(s,i,a[i][1]*SB);for(let j=0;j<nb;j++)edge(na+j,t,b[j][1]*SA);for(let i=0;i<na;i++)for(let j=0;j<nb;j++)if(!(a[i][0]&~b[j][0]))edge(i,na+j,SA*SB);let f=0;for(;;){let lev=new Int32Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let [v,c] of E[q[k]])if(c&&lev[v]<0){lev[v]=lev[q[k]]+1;q.push(v)}if(lev[t]<0)return f===SA*SB;let it=new Int32Array(N);function dfs(u,c){if(u===t)return c;for(;it[u]<E[u].length;it[u]++){let e=E[u][it[u]],[v,cap,j]=e;if(cap&&lev[v]===lev[u]+1){let z=dfs(v,Math.min(c,cap));if(z){e[1]-=z;E[v][j][1]+=z;return z}}}return 0}let z;while((z=dfs(s,SA*SB)))f+=z}}
let checks=0;for(let tr=0;tr<50000;tr++){let n=4+rnd(6),p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let G=Array.from({length:n},()=>Array.from({length:n},()=>new Map)),a=[];function rec(m){if(a.length===n){let i=a.indexOf(x),j=a.indexOf(y);if(i>=j)return;let mask=a.slice(0,j).reduce((v,x)=>v|1<<x,0),M=G[i][j];M.set(mask,(M.get(mask)??0)+1);return}for(let j=0;j<n;j++)if(!(m>>j&1)&&!(p[j]&~m)){a.push(j);rec(m|1<<j);a.pop()}}rec(0);for(let i=0;i<n;i++)for(let j=i+1;j<n-1;j++){let A=G[i][j],B=G[i][j+1];if(!A.size||!B.size)continue;checks++;if(!flow(A,B)){console.log(JSON.stringify({n,p,x,y,i:i+1,j:j+1,A:[...A],B:[...B],checks}));process.exit()}}}console.log({checks})
}
{
console.log("afterMovingMarkerCouplingSearch");
"use strict";let seed=0x619b2d;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function flow(A,B,r,n){let na=A.length,nb=B.length,N=na+nb+2,s=N-2,t=N-1,E=Array.from({length:N},()=>[]);function edge(u,v,c){E[u].push([v,c,E[v].length]);E[v].push([u,0,E[u].length-1])}
for(let i=0;i<na;i++)edge(s,i,nb);for(let j=0;j<nb;j++)edge(na+j,t,na);function pre(w){let a=[0];for(let x of w)a.push(a.at(-1)|1<<x);return a}let aa=A.map(pre),bb=B.map(pre);for(let i=0;i<na;i++)for(let j=0;j<nb;j++){let ok=true;for(let k=r;k<n;k++)if(aa[i][k]&~bb[j][k+1]){ok=false;break}if(ok)edge(i,na+j,na*nb)}
let f=0;for(;;){let lev=new Int32Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let [v,c] of E[q[k]])if(c&&lev[v]<0){lev[v]=lev[q[k]]+1;q.push(v)}if(lev[t]<0)return f===na*nb;let it=new Int32Array(N);function dfs(u,c){if(u===t)return c;for(;it[u]<E[u].length;it[u]++){let e=E[u][it[u]],[v,cap,j]=e;if(cap&&lev[v]===lev[u]+1){let z=dfs(v,Math.min(c,cap));if(z){e[1]-=z;E[v][j][1]+=z;return z}}}return 0}let z;while((z=dfs(s,na*nb)))f+=z}}
let checks=0,skip=0;for(let tr=0;tr<30000;tr++){let n=4+rnd(5),p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let G=Array.from({length:n},()=>Array.from({length:n},()=>[])),a=[];function rec(m){if(a.length===n){let i=a.indexOf(x),j=a.indexOf(y);if(i<j)G[i][j].push(a.slice());return}for(let j=0;j<n;j++)if(!(m>>j&1)&&!(p[j]&~m)){a.push(j);rec(m|1<<j);a.pop()}}rec(0);for(let i=0;i<n;i++)for(let j=i+1;j<n-1;j++){let A=G[i][j],B=G[i][j+1];if(!A.length||!B.length)continue;if(A.length*B.length>15000){skip++;continue}checks++;if(!flow(A,B,j,n)){console.log(JSON.stringify({n,p,x,y,i:i+1,j:j+1,A,B,checks,skip}));process.exit()}}}
console.log({checks,skip});
}
{
console.log("positiveAnchorShiftSearch");
let seed=0x316fff;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let checks=0,fixtures=0;for(let tr=0;tr<100000;tr++){let n=4+rnd(6),p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let j of [x,y].sort((a,b)=>a-b))if(z>=j)z++;
let G=Array.from({length:n},()=>Array.from({length:n},()=>Array(2*n+1).fill(0))),a=[];function f(mask){if(a.length===n){let i=a.indexOf(x),j=a.indexOf(y),k=a.indexOf(z);if(i<j&&j<k)G[i][j][n+k-j]++;return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);f(mask|1<<j);a.pop()}}f(0);
for(let i=0;i<n;i++)for(let j=i+1;j<n-1;j++){let A=G[i][j],B=G[i][j+1],sa=A.reduce((a,b)=>a+b,0),sb=B.reduce((a,b)=>a+b,0);if(!sa||!sb)continue;fixtures++;let aa=0,bb=0;for(let t=0;t<=2*n;t++){aa+=A[t];bb+=B[t];checks++;if(aa*sb>bb*sa){console.log(JSON.stringify({n,p,x,y,z,i:i+1,j:j+1,t:t-n,A,B,aa,bb,sa,sb,fixtures,checks}));process.exit()}}}}
console.log({checks,fixtures})
}
{
console.log("positiveAnchorMLRSearch");
let seed=0x316fff;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let checks=0,fixtures=0;for(let tr=0;tr<100000;tr++){let n=4+rnd(6),p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let j of [x,y].sort((a,b)=>a-b))if(z>=j)z++;
let G=Array.from({length:n},()=>Array.from({length:n},()=>Array(2*n+1).fill(0))),a=[];function f(mask){if(a.length===n){let i=a.indexOf(x),j=a.indexOf(y),k=a.indexOf(z);if(i<j&&j<k)G[i][j][n+k-j]++;return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)){a.push(j);f(mask|1<<j);a.pop()}}f(0);
for(let i=0;i<n;i++)for(let j=i+1;j<n-1;j++){let A=G[i][j],B=G[i][j+1],sa=A.reduce((a,b)=>a+b,0),sb=B.reduce((a,b)=>a+b,0);if(!sa||!sb)continue;fixtures++;for(let t=n+1;t<2*n;t++)for(let u=t+1;u<=2*n;u++){checks++;if(A[u]*B[t]<A[t]*B[u]){console.log(JSON.stringify({n,p,x,y,z,i:i+1,j:j+1,t:t-n,u:u-n,A,B,sa,sb,fixtures,checks}));process.exit()}}}}
console.log({checks,fixtures})
}
{
console.log("fixedEarlierSwapSearch");
let seed=0x615af;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let checks=0,rfail=0,lfail=0,exr=null,exl=null;for(let tr=0;tr<50000;tr++){let n=5+rnd(4),p=Array(n).fill(0),den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(p[j]>>i&1)p[j]|=p[i];let x=rnd(n),y=rnd(n-1);if(y>=x)y++;let z=rnd(n-2);for(let i of [x,y].sort((a,b)=>a-b))if(z>=i)z++;
let G=new Map,a=[];function rec(m){if(a.length===n){let i=a.indexOf(x),j=a.indexOf(y),k=a.indexOf(z);if(i>=j||j>=k)return;let l=k-j,key=[i,j,l].join(",");if(!G.has(key))G.set(key,[0,0,0]);let C=G.get(key);C[0]++;if(k+1<n&&!(p[a[k+1]]>>z&1)&&!(p[z]>>a[k+1]&1))C[1]++;if(k-1>j&&!(p[a[k-1]]>>z&1)&&!(p[z]>>a[k-1]&1))C[2]++;return}for(let j=0;j<n;j++)if(!(m>>j&1)&&!(p[j]&~m)){a.push(j);rec(m|1<<j);a.pop()}}rec(0);
for(let [key,A] of G){let [i,j,l]=key.split(",").map(Number),B=G.get([i,j+1,l].join(",")),C=G.get([i,j,l+1].join(",")),D=G.get([i,j+1,l+1].join(","));if(!B||!C||!D)continue;checks++;if(A[1]*B[0]<B[1]*A[0]){rfail++;if(!exr)exr={n,p,x,y,z,i:i+1,j:j+1,l,A,B,C,D}}if(C[2]*D[0]>D[2]*C[0]){lfail++;if(!exl)exl={n,p,x,y,z,i:i+1,j:j+1,l,A,B,C,D}}}}
console.log({checks,rfail,lfail,exr,exl});
}