const printResult = v => console.log(JSON.stringify(v));
const cap=[35,35,35], q=[16,16,16],r=[16,16,16],X=[12,14,14],Y=[20,18,18],D=[4,8,32],shift=[null,6,6],starts=[[12,12,4],[14,14,6],[14,14,32]], owner=0;
const td=[[0,12,1,0,14],[0,14,0,0,16],[1,14,0,0,16],[1,20,1,1,12]]; // side,source,through,hit,output
const dd=[[[0,0,12],[1,0,14]],[[0,1,12],[1,1,14]],[[0,0,12],[1,1,14],[2,2,32]],[[0,0,12],[2,0,14]]];
const pow=x=>x>=4&&Number.isInteger(Math.log2(x));
const A=cap.map((s,i)=>{
 const p=X[i]+Y[i];
 if(s<25||s%2!==1||!pow(q[i])||!pow(r[i])||!pow(p)||!pow(D[i])||Math.max(q[i],r[i],p,D[i])>s-1)throw i;
 if(p===32&&s===33)throw i;
 if(D[i]===4&&(owner!==i||p===s-1))throw i;
 if(starts[i].some(z=>z+2>s-1||z%2))throw i;
 if((i===owner)!==(shift[i]===null)||shift[i]!==null&&(!pow(shift[i]-2)||shift[i]>s-1))throw i;
 return [[q[i]-2,X[i],starts[i][0],starts[i][0]+2],
         [r[i]-2,Y[i],starts[i][1],starts[i][1]+2],
         [D[i],p+2,starts[i][2],starts[i][2]+2,...(shift[i]===null?[]:[shift[i]])]];
});
if(td.filter(T=>T[2]&&T[3]).length>1)throw td;
for(const [side,v,through,hit,w] of td){
 const known=through?(side===0?X[owner]:Y[owner]):(side===0?q[owner]-2:r[owner]-2);
 if(v!==known||w>cap[owner]-1)throw [side,v,w,known];
 if(!hit&&w!==v+2)throw [v,w];
 if(hit){
  const k=w-1; if(k<1||k>=v||k%2===0||pow(v-k+1))throw [v,k];
  if(through&&pow(k+(side===0?Y[owner]:X[owner])+1))throw [v,k];
 }
 A[owner][1-side].push(w);
}
let covered=0, ddLengths=[];
for(const E of dd){
 const [a,b,...c]=E, m=a[0]===0||b[0]===0?3:5;
 if(a[0]===b[0])throw E;
 let d=a[2]+b[2]+2;
 if(c.length){if(c.length!==1||a[1]===b[1]||c[0][0]===a[0]||c[0][0]===b[0]||c[0][1]!==2)throw E;d+=c[0][2];}
 else if(a[1]!==b[1])throw E;
 if(!pow(d+m+1))throw [d,E];ddLengths.push(d);
 covered|=(1<<(a[0]+6))|(1<<(b[0]+6));
 for(const [i,t,z] of E){if(z%2||z<2||t===2&&(z<4||z===4&&i!==owner)||z>cap[i]+(t===2?1:-1))throw E; A[i][t].push(z);covered|=t===2?(1<<i)|(1<<(i+3)):(1<<(i+3*t));}
}
if(covered!==511)throw covered;
const counts=[];
for(const [i,j] of [[0,1],[0,2],[1,2]]){
 const k=3-i-j,m=i===0?3:5,S=new Set;
 function forbid(d){S.add(d);for(let a=m;a<=14;a++)if(pow(a+d+2))throw {i,j,a,d};}
 for(let t=0;t<2;t++){
  for(let x of A[i][t])for(let y of A[j][t])forbid(x+y+2);
  for(let x of A[i][t])for(let y of A[j][1-t])for(let z of A[k][2])forbid(x+y+z+2);
 }
 for(let x of A[i][2])for(let y of A[j][2])if(pow(x+y))throw [i,j,x,y];
 counts.push({card:S.size,min:Math.min(...S)});
}
printResult({cap,covered,ddLengths,counts});
