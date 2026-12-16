'use strict';
function text(x){ console.log(JSON.stringify(x)); }
{
const n=7,m=9,A=Array(n).fill(0), pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);const idx=(u,v)=>pairs.findIndex(([i,j])=>i===Math.min(u,v)&&j===Math.max(u,v)); const visited=new Set(), rep=[];
function orb(edges){const st=[],v=Array(n).fill(false);let c=0;const dfs=()=>{if(st.length===n){let code=0;for(const [i,j]of edges)code|=1<<idx(st[i],st[j]);visited.add(code);c++;return}for(let k=0;k<n;k++)if(!v[k]){v[k]=true;st.push(k);dfs();st.pop();v[k]=false;}};dfs();}
function sel(u,v){return !(A[u]>>v&1)&&!(A[u]&A[v]);}
function fits(gs,i,used){if(i===gs.length)return true;function rec(start,list){if(list.length===gs[i])return fits(gs,i+1,list.reduce((t,x)=>t|1<<x,used));for(let j=start;j<n;j++)if(!(used>>j&1)&&list.every(x=>sel(x,j))&&rec(j+1,[...list,j]))return true;return false}return rec(0,[])}
function dfs(s,l,code){if(!l){if(visited.has(code))return;const E=pairs.filter((_,k)=>code>>k&1);const before=visited.size;orb(E);const far=pairs.filter(([i,j])=>sel(i,j));rep.push({E,far,types:[[2,2],[2,2,2]].map(gs=>fits(gs,0,0)),mult:visited.size-before});return}for(let k=s;k<=pairs.length-l;k++){const [i,j]=pairs[k];let valid=true;for(let v=0;v<n;v++)if((A[i]>>v&1)&&(A[v]&A[j])){valid=false;break}if(valid){A[i]|=1<<j;A[j]|=1<<i;dfs(k+1,l-1,code|1<<k);A[i]^=1<<j;A[j]^=1<<i}}}
dfs(0,m,0);text(rep);
}
{
const n=8,m=11,A=Array(n).fill(0), pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);const idx=(u,v)=>pairs.findIndex(([i,j])=>i===Math.min(u,v)&&j===Math.max(u,v)); const visited=new Set(), rep=[];
function orb(edges){const st=[],v=Array(n).fill(false);let c=0;const dfs=()=>{if(st.length===n){let code=0;for(const [i,j]of edges)code|=1<<idx(st[i],st[j]);visited.add(code);c++;return}for(let k=0;k<n;k++)if(!v[k]){v[k]=true;st.push(k);dfs();st.pop();v[k]=false;}};dfs();}
function sel(u,v){return !(A[u]>>v&1)&&!(A[u]&A[v]);}
function fits(gs,i,used){if(i===gs.length)return true;function rec(start,list){if(list.length===gs[i])return fits(gs,i+1,list.reduce((t,x)=>t|1<<x,used));for(let j=start;j<n;j++)if(!(used>>j&1)&&list.every(x=>sel(x,j))&&rec(j+1,[...list,j]))return true;return false}return rec(0,[])}
function dfs(s,l,code){if(!l){if(visited.has(code))return;const E=pairs.filter((_,k)=>code>>k&1);const before=visited.size;orb(E);const far=pairs.filter(([i,j])=>sel(i,j));rep.push({E,far,types:[[3,2],[2,2,2]].map(gs=>fits(gs,0,0)),mult:visited.size-before});return}for(let k=s;k<=pairs.length-l;k++){const [i,j]=pairs[k];let valid=true;for(let v=0;v<n;v++)if((A[i]>>v&1)&&(A[v]&A[j])){valid=false;break}if(valid){A[i]|=1<<j;A[j]|=1<<i;dfs(k+1,l-1,code|1<<k);A[i]^=1<<j;A[j]^=1<<i}}}
dfs(0,m,0);text(rep);
}
{
for(const [G,u,target] of [[[3,2,2],2,13],[[3,3,1],3,16],[[3,2,2],3,16],[[3,3],5,18]]) {
let base=0;const groups=G.map(g=>Array.from({length:g},()=>base++)), O=Array.from({length:u},()=>base++);
const a=Array(base).fill(0); const factors=[];const ext=[];
for(let i=0;i<u;i++)for(let j=i+1;j<u;j++)ext.push([O[i],O[j]]);
function no4(e){for(const [x,y]of e){for(let j=0;j<base;j++)if((a[x]>>j&1)&&(a[j]&a[y]))return false;a[x]|=1<<y;a[y]|=1<<x}return true}
function addBundle(L, cap){factors.push({L,cap});}
function getMatch(A,B){const R=[];const rec=(k,used,l)=>{if(k===A.length){R.push(l);return}rec(k+1,used,l);for(const y of B)if(!(used>>y&1))rec(k+1,used|1<<y,[...l,[A[k],y]]);};rec(0,0,[]);return R;}
const Ol=[];for(let w=0;w<1<<ext.length;w++){const e=ext.filter((_,j)=>w>>j&1);a.fill(0);if(no4(e))Ol.push(e)}a.fill(0);addBundle(Ol,Math.max(...Ol.map(x=>x.length)));
for(let i=0;i<G.length;i++)for(let j=i+1;j<G.length;j++)addBundle(getMatch(groups[i],groups[j]),Math.min(G[i],G[j]));
for(const v of O)for(const g of groups)addBundle([[],...g.map(w=>[[v,w]])],1);
const suffix=[0];for(let i=factors.length-1;i>=0;i--)suffix.unshift(suffix[0]+factors[i].cap);
let states=0,count=0,ex;const valid=new Set();
function dfs(i,m){if(m+suffix[i]<target)return;++states;if(i===factors.length){++count;valid.add(a.join(','));if(!ex)ex=a.flatMap((l,i)=>Array.from({length:base},(_,j)=>i<j&&(l>>j&1)?[[i,j]]:[]).flat()); return}
const ac=a.slice();
for(const e of factors[i].L)if(m+e.length+suffix[i+1]>=target){if(no4(e))dfs(i+1,m+e.length);for(let j=0;j<base;j++)a[j]=ac[j];}
}
dfs(0,0);
let orbit=0;if(count){const seen=new Set(), X=[0,1,2];for(const i of X)for(const j of X)if(i!==j)for(let ff=0;ff<16;ff++){let p=[i,j,3-i-j,3+(ff&1),4-(ff&1),5+(ff>>1&1),6-(ff>>1&1),7+(ff>>2&1),8-(ff>>2&1)];if(ff>>3&1)for(let z=3;z<=6;z++)p[z]+=p[z]<5?2:-2;const t=Array(base).fill(0);for(const [v,w] of ex){t[p[v]]|=1<<p[w];t[p[w]]|=1<<p[v]}const key=t.join(',');if(!valid.has(key))throw Error('orbit outside roster');seen.add(key)}orbit=seen.size;if(orbit!==count)throw Error('roster outside orbit');}
text({G,u,target,states,count,orbit,ex});}
}
