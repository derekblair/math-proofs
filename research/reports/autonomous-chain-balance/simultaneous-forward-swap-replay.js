"use strict";
const A=(()=>{
function words(R){let n=R.length,D=R.map((_,j)=>R.reduce((s,r,i)=>s|((r>>j&1)<<i),0)),E=[];function f(I,L){if(I===(1<<n)-1){E.push(L);return}for(let i=0;i<n;i++)if(!(I>>i&1)&&!(D[i]&~I))f(I|1<<i,L+i);}f(0,"");return {E,D};}
function sw(L,i){return L.replace(i+"","X").replace(i+1+"",i+"").replace("X",i+1+"");}
function valid(R,L,M){for(let i=0;i<R.length;i++)if(M>>i&1)for(let j=i+1;j<R.length;j++)if((M>>j&1)&&(R[i]>>j&1)&&L.indexOf(i+"")>L.indexOf(j+""))return false;return true;}
let stats={posets:0,pairs:0,applicable:0,hiddenApplicable:0,inducedLegal:0};for(let n=4;n<=6;n++){let ed=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ed.push([i,j]);let S=new Set;for(let m=0;m<1<<ed.length;m++){let R=Array(n).fill(0);for(let k=0;k<ed.length;k++)if(m>>k&1)R[ed[k][0]]|=1<<ed[k][1];for(let i=n-1;i>=0;i--)for(let j=i+1;j<n;j++)if(R[i]>>j&1)R[i]|=R[j];let key=R.join();if(S.has(key))continue;S.add(key);stats.posets++;let {E,D}=words(R);
for(let i=0;i<n-1;i++)for(let j=i+2;j<n-1;j++){if((R[i]>>(i+1)&1)||(R[j]>>(j+1)&1))continue;stats.pairs++;let M=0;for(let x of [i,j]){let y=x+1,Pr=D[y]&~D[x],Su=R[x]&~R[y];M|=1<<x|1<<y;for(let a=0;a<n;a++){if((Pr>>a&1)&&!(R[a]&Pr))M|=1<<a;if((Su>>a&1)&&!(D[a]&Su))M|=1<<a;}}
for(let L of E)if(L.indexOf(i+"")<L.indexOf(i+1+"")&&L.indexOf(j+"")<L.indexOf(j+1+"")){stats.applicable++;if(M!==(1<<n)-1)stats.hiddenApplicable++;
let Z=sw(sw(L,i),j),S=valid(R,Z,M),T=valid(R,Z,(1<<n)-1);if(S!==T)throw Error(JSON.stringify({R,L,Z,M}));if(S)stats.inducedLegal++;}}}}
const R=[116,104,96,64,0,64,0],{E}=words(R),S=new Set(E),start="0213456",end="1302456",F=[start];for(let i=0;i<F.length;i++)for(let j=0;j<5;j++)if(F[i].indexOf(j+"")<F[i].indexOf(j+1+"")){let q=sw(F[i],j);if(S.has(q)&&!F.includes(q))F.push(q)}
if(!S.has(end)||sw(sw(start,0),2)!==end||F.includes(end))throw Error("no new edge");
let tables=[];for(let k of [2,3]){let C=[0,0,0,0];for(let L of E)C[+(L.indexOf("1")<L.indexOf("0"))+2*(L.indexOf(k+1+"")<L.indexOf(k+""))]++;tables.push(C)}
return {stats,reachable:F,tables};
})();
const B=(()=>{
function maxf(score,A){let n=score.length,S=n,T=n+1,G=Array.from({length:n+2},()=>[]),need=score.reduce((a,s)=>a+Math.max(0,-s),0);function edge(i,j,c){G[i].push({j,c,r:G[j].length});G[j].push({j:i,c:0,r:G[i].length-1})}
for(let [i,j] of A)edge(i,j,need+1);for(let i=0;i<n;i++)if(score[i]<0)edge(S,i,-score[i]);else if(score[i]>0)edge(i,T,score[i]);let flow=0;for(;;){let lv=Array(n+2).fill(-1),q=[S];lv[S]=0;for(let i=0;i<q.length;i++)for(let v of G[q[i]])if(v.c>0&&lv[v.j]<0){lv[v.j]=lv[q[i]]+1;q.push(v.j)}if(lv[T]<0)break;let N=Array(n+2).fill(0);function dfs(i,f){if(i===T)return f;for(;N[i]<G[i].length;N[i]++){let v=G[i][N[i]];if(v.c<=0||lv[v.j]!==lv[i]+1)continue;let h=dfs(v.j,Math.min(f,v.c));if(h){v.c-=h;G[v.j][v.r].c+=h;return h}}return 0}let h;while(h=dfs(S,need+1))flow+=h;}return flow===need}
function verify(R){let n=R.length,D=R.map((_,j)=>R.reduce((s,r,i)=>s|((r>>j&1)<<i),0)),E=[];function go(I,L){if(I===(1<<n)-1){E.push(L);return;}for(let i=0;i<n;i++)if(!(I>>i&1)&&!(D[i]&~I))go(I|1<<i,L+i);}go(0,"");let M=new Map(E.map((e,i)=>[e,i])),S=[],A=[],V=[];function sw(e,i){return e.replace(i+"","X").replace(i+1+"",i+"").replace("X",i+1+"");}
const pc=n=>{let c=0;while(n){n&=n-1;c++;}return c;};for(let i=0;i<E.length;i++)for(let k=1;k<1<<(n-1);k++){if(k&(k>>1))continue;let ok=true,e=E[i];for(let j=0;j<n-1;j++)if(k>>j&1){if(e.indexOf(j+"")>e.indexOf(j+1+"")){ok=false;break}e=sw(e,j);}let p=M.get(e);if(ok&&p!==undefined){A.push([i,p]);if(pc(k)===1)S.push([i,p]);}}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(R[i]>>j&1)){V.push({ab:[i,j],inv:E.map(e=>+(e.indexOf(j+"")<e.indexOf(i+"")))});}
let two=[],sin=[],all=[];for(let i=0;i<V.length;i++)for(let j=i;j<V.length;j++)for(let k=j;k<V.length;k++){let q=E.map((_,h)=>V[i].inv[h]+V[j].inv[h]+V[k].inv[h]-1);if(maxf(q,A)){let x=[V[i].ab,V[j].ab,V[k].ab];all.push(x);if(maxf(q,S))sin.push(x);else two.push(x)}}
return {R,E:E.length,s:S.length,m:A.length,certificate:all[0],nAll:all.length,nSingle:sin.length,nBenefit:two.length,strictBenefit:two[0]};}
return [[84,40,64,32,64,0,0],[104,80,32,64,0,0,0]].map(verify);
})();
if(A.stats.posets!==5221||A.stats.applicable!==224610||A.stats.hiddenApplicable!==183445||B.length!==2||B.some(v=>!v.certificate||v.nSingle!==0))throw Error("verification failed");
console.log(JSON.stringify({exhaustive:A,orbitFlow:B}));
