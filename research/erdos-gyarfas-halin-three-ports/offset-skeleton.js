const printResult = x => console.log(JSON.stringify(x));
function inspect(name, E, low, high) {
 const A=[[],[],[]];E.forEach(([x,y,w],i)=>{A[x].push([y,w,i]);A[y].push([x,w,i]);});
 const seenCycles=new Set(), paths=[];
 const pairs=[[0,1],[0,2],[1,2]];
 const walk=(s,t,v,U,F,z,S)=>{
   if(v===t && F.size){S.add(z);return;}
   for(const [w,d,j] of A[v])if(!F.has(j)&&(!U.has(w)||w===t))
        walk(s,t,w,new Set([...U,w]),new Set([...F,j]),z+d,S);
 };
 for(let j=0;j<3;j++) {
   const [s,t]=pairs[j], R=new Set();walk(s,t,s,new Set([s]),new Set(),0,R);
   const list=[...R].sort((x,y)=>x-y);paths.push(list);
   for(const p of list)for(let a=low[j];a<=high;a++)if(isDyadic(p+a+2))throw {name,p,a};
 }
 for(let i=0;i<3;i++)walk(i,i,i,new Set([i]),new Set(),0,seenCycles);
 for(const L of seenCycles)if(isDyadic(L))throw {name,L};
 const target=name==="same"?[62,510,4094]:[32768,63,511];
 for(let i=0;i<3;i++)if(!paths[i].includes(target[i]))throw {name,i,target:target[i]};
 if(name==="same"&&!paths[0].includes(32768))throw name;
 printResult({name,low,high,paths,cycles:[...seenCycles].sort((x,y)=>x-y)});
}
function isDyadic(x){return x>=4 && (x&(x-1))===0;}
const same=[[0,1,62],[0,2,510],[1,2,4094],[0,1,32768]], mixed=[[0,1,32768],[0,2,63],[1,2,511]];
for(const [low,high] of [[[2,2,3],6],[[3,3,5],14]]){
 inspect("same",same,low,high);inspect("mixed",mixed,low,high);
}
