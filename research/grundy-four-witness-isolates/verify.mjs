import assert from 'node:assert/strict';
const pop=x=>x.toString(2).replaceAll("0","").length;
function union(A,S,limit){let p=S;for(let i=0;i<limit;i++)if(S>>i&1)p|=A[i];return p;}
function reach(A,S,t){for(;;){const p=union(A,S,t);if(p===S)return S;S=p;}}
function add(G,a,b){G[a]|=1<<b;G[b]|=1<<a;}
function graph(t,W,E){const A=Array(t+W.length).fill(0),U=Array(t).fill(0);
 for(const [a,b] of E)add(A,a,b);
 W.forEach(([a,b],i)=>{add(A,a,t+i);add(A,b,t+i);add(U,a,b);});return [A,U];}
function score(A){const d=new Uint8Array(1<<A.length);for(let s=d.length-1;s>=0;s--)for(const m of A)if((s|m)!==s)d[s]=Math.max(d[s],1+d[s|m]);return d[0];}
const hist=[0,0,0,0,0],single=[0,0,0,0,0],double=[0,0,0,0,0],big=[];
function check(t,[A,U]){
 if(A.some((a,i)=>pop(a)<(i<t?3:2)||A.slice(i+1).some(b=>pop(a&b)>1)))return false;
 const I=U.reduce((p,a,i)=>a?p:p|(1<<i),0),m=pop(I);if(m>4)return false;
 let R=0;const C=[];
 for(let q=((1<<t)-1)^I;q;){const c=reach(U,q&-q,t);C.push(c);R+=pop(c)-1;q&=~c;}
 const g=score(A);let u1=Array.from({length:t},(_,i)=>i).some(i=>I>>i&1&&(A[i]&I)),u2=false;
 for(let i=0;i<t;i++)if(I>>i&1&&C.some(c=>pop(A[i]&c)===1)){u1=true;u2||=!!(A[i]&I);}
 assert(g>=2*R+(u2?2:u1?1:0));assert((g+2)*(g+4)>=8*A.length);
 hist[m]++;if(u1)single[m]++;if(u2)double[m]++;
 return [m,R,A.length,g,u1,u2];
}
let all=0;
for(let t=2;t<=5;t++){const P=[];for(let x=0;x<t;x++)for(let y=x+1;y<t;y++)P.push([x,y]);
 const ls=Array.from({length:1<<P.length},(_,s)=>P.filter((_,i)=>s>>i&1));
 for(const W of ls)for(const E of ls){check(t,graph(t,W,E));all++;}
}
const P=[];for(let i=0;i<5;i++){P.push([i,(i+1)%5],[i+5,(i+2)%5+5],[i,i+5]);}
const spokes=[0,1,2,3,4].map(i=>[i,i+5]);
for(const W of [spokes,[...spokes.slice(0,4),[4,0]],spokes.slice(0,4),[...spokes.slice(0,3),[2,3]],spokes.slice(0,3)])big.push(check(10,graph(10,W,P)));
assert.deepEqual(big.map(x=>x[0]),[0,1,2,3,4]);
const code=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]], edges=[];
for(let i=0;i<4;i++)for(let j=0;j<3;j++)edges.push([6+i,2*j+code[i][j]]);
const binary=check(10,graph(10,[[0,1],[2,3],[4,5]],edges));
assert.deepEqual(binary,[4,3,13,8,true,false]);
console.log({all,hist,single,double,big,binary});
