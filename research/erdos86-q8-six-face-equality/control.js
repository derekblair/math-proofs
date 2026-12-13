'use strict';
const text=x=>console.log(JSON.stringify(x));
const C=[735,534,333,177,66,0,0,105,345], B=[40,30,20,11,4,0,0,5,16],P=[],a=Array(9).fill(0), D=[1,2,3,4,7,8];const p=d=>(d-5)*(d-6)/2;
function go(i,c,b){if(i===6){a[6]=43-D.reduce((z,d)=>z+(d-5)*a[d],0);a[5]=128-a[6]-D.reduce((z,d)=>z+a[d],0);if(Math.min(a[5],a[6])>=0)P.push(a.slice());return}
 const d=D[i];for(a[d]=0;a[d]<=Math.min(c/C[d],b/B[d]);a[d]++)go(i+1,c-C[d]*a[d],b-B[d]*a[d]);}
go(0,1149,82);
const mask=pr=>{let f=0;
for(let t=4;t<=7;t++){const u=7-t, target=3*t-11, n=(t+1)*(u+1);let A=Array.from({length:n},()=>0);A[0]=1;
for(let d=1;d<=8;d++)for(let j=0;j<pr[d];j++){const R=Array.from({length:n},()=>0);
for(let i=0;i<=t;i++)for(let k=0;k<=u;k++)if(A[i*(u+1)+k])for(let i2=0;i2<=Math.min(d,6,t-i);i2++)for(let k2=0;k2<=Math.min(8-d,6-i2,u-k);k2++)R[(i+i2)*(u+1)+k+k2]|=A[i*(u+1)+k]<<p(d-i2+k2);
for(let i=0;i<n;i++)R[i]&=(1<<(target+1))-1;
A=R;
}
if(A[n-1]>>target&1)f|=1<<(t-4);
}
return f};
if(P.length!==783 || new Set(P.map(x=>x.join(','))).size!==783)throw Error('profile roster');
const rows=P.map(pr=>[pr.reduce((x,c,d)=>x+c*p(d),0),mask(pr)]);
const hist={};for(const [x,y]of rows)hist[y]=(hist[y]??0)+1;
let all=0,allow=0, upper=0;const bucket={};for(const [X,a]of rows)for(const [Y,b]of rows)if(X+Y<=40){all++;if([4,5,6,7].some(t=>(a&b)>>(t-4)&1&&X+Y<=40-2*t)){allow++;upper=Math.max(upper,X+Y);bucket[X+Y]=(bucket[X+Y]??0)+1;}}
text({all,allow,upper,hist,bucket});
