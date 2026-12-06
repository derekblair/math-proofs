const n=10,vertices=Array.from({length:n},(_,i)=>i),red=vertices.map(x=>[x,(x+1)%n]),base=[[2,6,9,1,3,5,8],[4,7,0]];
const check=(b,t)=>{if(!b)throw Error(t)};
function blue(d){return base.flatMap((c,i)=>c.map((x,j)=>[x,c[(j+((d>>i&1)?c.length-1:1))%c.length]]))}
function count(E){let a=vertices.map(x=>E.filter(e=>e[0]===x).map(e=>e[1]));function dfs(x,m){if(m===1023)return +a[x].includes(0);return a[x].filter(y=>!(m>>y&1)).reduce((s,y)=>s+dfs(y,m|1<<y),0)}return dfs(0,1)}
function counts(d){let b=blue(d),E=[...red,...b];return {ham:count(E),flips:b.map(([x,y])=>{let Q=[[x,y]];for(let z=y;z!==x;z=(z+1)%n)Q.push([z,(z+1)%n]);return count(E.map(([u,v])=>Q.some(([a,b])=>u===a&&v===b)?[v,u]:[u,v]))})}}
let result=vertices.slice(0,4).map(counts);check(result[0].ham===1&&result[0].flips.every(x=>x===0),"fixed orientation failure");check(result[1].ham===4,"free orientation succeeds");
let E=[...red,...blue(0)],U=[...E,...E.map(([x,y])=>[y,x])];check(count(U)===144,"undirected count");let cuts=0;for(let K=0;K<1024;K++){if(vertices.filter(x=>K>>x&1).length>3)continue;cuts++;let S=1<<vertices.find(x=>!(K>>x&1));for(let i=0;i<n;i++)for(let [x,y]of U)if((S>>x&1)&&!(K>>y&1))S|=1<<y;check(S===(1023^K),"connectivity")}
console.log({result,cuts,undirectedHamiltonCycles:count(U)/2});
