
const target=[[4,2,1],[6,3],[1]];const f=(a,b)=>target[a]?.[b]||0;
const g=(a,b)=>a*f(a-1,b)+b*f(a,b-1)+(4-a-b)*f(a,b);
let checks=0,lc=0;const rot=(t,a,b)=>a<0||b<0||a+b>2?0:t===0?f(a,b):t===1?f(a,2-a-b):f(2-a-b,a);
for(let t=0;t<3;t++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){if(a>0){lc++;if(rot(t,a,b)**2<rot(t,a-1,b)*rot(t,a+1,b))throw Error('LC');}if(b>0){lc++;if(rot(t,a,b)**2<rot(t,a,b-1)*rot(t,a,b+1))throw Error('LC');}for(let i=a+1;i<3;i++)for(let j=b+1;j<3;j++){checks++;if(rot(t,a,b)*rot(t,i,j)>rot(t,i,b)*rot(t,a,j))throw Error('CPC');}}
if(g(1,0)*g(0,1)!==220||g(0,0)*g(1,1)!==224)throw Error('barrier');
let triples=[];for(let x=0;x<5;x++)for(let y=0;y<5;y++)for(let z=0;z<5;z++)if(x!==y&&y!==z&&z!==x)triples.push([x,y,z]);
let edges=[];for(let j=1;j<5;j++)for(let i=0;i<j;i++)edges.push([i,j]);
let posets=0,triplesChecked=0,scaledRealizations=0;
for(let mask=0;mask<1<<edges.length;mask++){
 let P=Array(5).fill(0);for(let i=0;i<edges.length;i++)if(mask&(1<<i)){let[a,b]=edges[i];P[b]|=1<<a;}
 let C=triples.map(()=>Array.from({length:3},(_,a)=>Array(3-a).fill(0))),w=[];
 function go(m){if(m===31){for(let t=0;t<triples.length;t++){let[x,y,z]=triples[t].map(v=>w.indexOf(v));if(x<y&&y<z)C[t][y-x-1][z-y-1]++;}return;}for(let j=0;j<5;j++)if(!(m&(1<<j))&&(P[j]&m)===P[j]){w.push(j);go(m|1<<j);w.pop();}}go(0);
 for(let F of C){triplesChecked++;let r=F[0][2];if(r&&F.every((row,a)=>row.every((v,b)=>v===r*f(a,b))))scaledRealizations++;}
 posets++;
}
if(scaledRealizations)throw Error('unexpected actual obstruction');
console.log(JSON.stringify({checks,lc,oldArray:target,newArray:Array.from({length:4},(_,a)=>Array.from({length:4-a},(_,b)=>g(a,b))),posets,triplesChecked,scaledRealizations}));
