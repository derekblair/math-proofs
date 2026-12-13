// Multi-D branch charge oracle, independent of typed roster or mate matching.
const out=[];
for(const cycleLengths of [[10],[12],[10,12],[10,10,14],[18,20]]){
 let n=cycleLengths.reduce((a,b)=>a+b,0), G=Array.from({length:n},()=>[]),part=[],at=0,anchor=[];
 const edge=(x,y)=>{G[x].push(y);G[y].push(x);};
 for(const len of cycleLengths){
  anchor.push(at);for(let j=0;j<len;j++){part[at+j]=j&1;edge(at+j,at+(j+1)%len);}at+=len;
 }
 for(let j=1;j<anchor.length;j++)edge(anchor[j-1]+(j===1?0:2),anchor[j]+1);
 const type=m=>G[m].filter(y=>G[y].length===2).length;
 let checked=0,multiD=0;
 for(let m=0;m<n;m++)if(part[m]===0)for(const x of G[m]){
  let formula=0;
  for(const M of G[x])if(M!==m){
   if(G[M].length===2){const y=G[M].find(y=>y!==x);formula+=G[y].length-1;}
   else formula+=(G[x].length===2?5:4)-type(M);
  }
  let direct=0;
  for(const M of G[x])if(M!==m)for(const y of G[M])if(y!==x)for(const z of G[y])if(z!==M)direct++;
  if(direct!==formula)throw [m,x,direct,formula];
  checked++;if(G[x].filter(y=>G[y].length===2).length>=2)multiD++;
 }
 out.push({cycleLengths,checked,multiD});
}
console.log(JSON.stringify(out));
