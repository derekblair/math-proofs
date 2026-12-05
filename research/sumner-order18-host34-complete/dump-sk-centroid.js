'use strict';
const fs=require('fs'),N=18;
const rooted=[[],[[]]];
for(let n=2;n<=N/2;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function parts(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;parts(r-b,i,z.concat([w]));}
 }
 parts(n-1,0,[]);rooted[n]=P;
}
const expected=[1,24,341,2236,8308,18789,27881,28389,20688,11053,4433,1345,314,56,8,1];
const files=Object.fromEntries(expected.map((n,i)=>[i+2,fs.openSync('SK'+(i+2)+'.new','w')]));
const count=expected.map(()=>0);
function emit(t){
 const G=[],E=[];
 function walk(t,p){
  const u=G.length;G.push(0);
  if(p>=0){E.push(p,u);G[p]++;G[u]++;}
  for(const w of t)walk(w,u);
 }
 walk(t,-1);
 const L=G.filter(d=>d===1).length;
 if(G.length!==N||E.length!==2*(N-1))throw Error('not an N-tree');
 count[L-2]++;fs.writeSync(files[L],E.join(' ')+'\n');
}
const pool=rooted.slice(0,N/2).flatMap((xs,b)=>xs.map(t=>[b,t]));
function unicent(r,j,z){
 if(!r){emit(z);return;}
 for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;unicent(r-b,i,z.concat([w]));}
}
unicent(N-1,0,[]);
const middle=rooted[N/2];
for(let i=0;i<middle.length;i++)for(let j=i;j<middle.length;j++)emit([...middle[i],middle[j]]);
for(let i=0;i<expected.length;i++)if(count[i]!==expected[i])throw Error(JSON.stringify(count));
for(const [L,fd] of Object.entries(files)){fs.closeSync(fd);fs.renameSync('SK'+L+'.new','SK'+L+'.txt');}
console.log('COMPLETE',count.join(' '));
