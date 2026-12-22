/* Independent bit-mask replay of no rootable markers and open profiles. */
const blue=[[16,26,24],[14,6,20,18,0,8,10,2,22,4,12],[23,19,25,1,27,11,7,5,3,17,15,9,13,21]];
const n=28,full=(1<<n)-1,ad=Array(n).fill(0);
for(const c of blue)c.forEach((v,i)=>{ad[v]|=1<<c[(i+1)%c.length];ad[c[(i+1)%c.length]]|=1<<v});
const alt=[27,0,1,25,19,18,20,6,14,12,4,22,2,10,8,9,13,21,23,24,26,16,15,17,3,5,7,11];
const red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
if(new Set(alt).size!==n||!alt.every((a,i)=>{const b=alt[(i+1)%n];return red(a,b)||((ad[a]>>b)&1)}))throw Error("alternate");
const numRed=alt.reduce((z,a,i)=>z+(red(a,alt[(i+1)%n])?1:0),0);
let open=0,closed=0;
const mask=(x,y)=>((1<<y)-1)^((1<<x)-1); // indices x..y-1
function visit(i,s,b,k,first,last) {
 if(i>=n){
  if(!k)return;open++;
  const missing=(((s<<1)|(s>>>1))&full)&~b;
  if(!missing)throw Error("no open defect");
  if(first>0&&!(missing&~(1<<(first-1)))&&s!==(1<<(n-1)))throw Error("left profile");
  if(last<n-1&&!(missing&~(1<<(last+1)))&&s!==1)throw Error("right profile");
  if(k<2||((s&1)&&(s>>(n-1)&1)))return;closed++;
  const cycMissing=(missing | ((s&1)?1<<(n-1):0) | ((s>>(n-1)&1)?1:0)) & ~b;
  const wrap=mask(0,first)|mask(last+1,n);
  if(!(cycMissing&~wrap))throw Error("wrap gap");
  let p=first;
  for(let v=first+1;v<=last;v++)if(s>>v&1){if(!(cycMissing&~mask(p+1,v)))throw Error("internal gap");p=v;}
  return;
 }
 visit(i+1,s,b,k,first,last);
 visit(i+2,s|(1<<i),b|ad[i],k+1,k?first:i,i);
}
visit(0,0,0,0,0,0);
console.log(JSON.stringify({open,closed,numRed}));