const printResult = value => console.log(JSON.stringify(value));
// Independent validator for one numerical CSP witness; no graph is asserted.
const a=[
 {s:25,Q:[4,8],through:[2,6],D:8,W:[2,6,8],shift:10},
 {s:35,Q:[32,32],through:[28,4],D:4,W:[28,26,26],shift:null},
 {s:35,Q:[32,32],through:[28,4],D:32,W:[28,30,32],shift:34},
];
const pow=x=>x>=4&&Number.isInteger(Math.log2(x));
const owner=1;
const S=a.map(({s,Q,through,D,W,shift},i)=>{
 const p=through[0]+through[1];
 if(s<25||s%2!==1||!Q.every(pow)||!pow(D)||!pow(p)||p>s-1||D>s-1||Q.some(q=>q>s-1))throw {i,p};
 if(D===4 && (i!==owner||p===s-1))throw i;
 if(W.some(z=>z%2||z+2>s-1))throw {i,W};
 if((shift===null)!==(i===owner)||shift!==null&&(!pow(shift-2)||shift>s-1))throw {i,shift};
 return [
  [...new Set([Q[0]-2,through[0],W[0],W[0]+2])],
  [...new Set([Q[1]-2,through[1],W[1],W[1]+2])],
  [...new Set([D,p+2,W[2],W[2]+2,...(shift===null?[]:[shift])])],
 ];
});
const counts=[];
for(const [i,j] of [[0,1],[0,2],[1,2]]){
 const k=3-i-j, m=i===0?3:5, seen=new Set;
 const chk=d=>{seen.add(d);for(let e=m;e<=14;e++)if(pow(e+d+2))throw {i,j,d,e};};
 for(let t=0;t<2;t++){
  for(let x of S[i][t])for(let y of S[j][t])chk(x+y+2);
  for(let x of S[i][t])for(let y of S[j][1-t])for(let z of S[k][2])chk(x+y+z+2);
 }
 for(let x of S[i][2])for(let y of S[j][2])if(pow(x+y))throw {i,j,x,y};
 counts.push({pair:[i,j],count:seen.size,minimum:Math.min(...seen)});
}
printResult({sizes:a.map(z=>z.s),sum:a.reduce((s,z)=>s+z.s,0),S,counts});
