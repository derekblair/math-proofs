const ok=(v,m)=>{if(!v)throw Error(m)}, P=1000000007n;
function md(x){let a=x%P;return a<0n?a+P:a;}
function pow(a,b){let c=1n;for(;b;b>>=1n,a=a*a%P)if(b&1n)c=c*a%P;return c;}
function rk(A){let s=A.length;for(let i=0;i<s;i++){
  let p=A.findIndex((r,j)=>j>=i&&r[i]!==0n);if(p<0)return false;[A[i],A[p]]=[A[p],A[i]];
  let z=pow(A[i][i],P-2n);for(let j=i+1;j<s;j++){let c=A[j][i]*z%P;for(let k=i;k<s;k++)A[j][k]=md(A[j][k]-c*A[i][k]);}}
 return true;
}
function wt(x){let y=0;for(;x;x&=x-1)y++;return y;}
let cuts=0,mat=0,scoreTests=0;
for(let n=3;n<=8;n++){
 let N=1<<n,T=N>>1,D=1n<<26n, U=Array.from({length:N},(_,x)=>x), pts=U.map(x=>{
   let q=0;for(let i=0;i<n;i++)if((x>>>i)&1)for(let j=i+1;j<n;j++)if((x>>>j)&1)q+=1+(i+1)*(j+2);
   let R=D*BigInt(2*x-2*T+1)+BigInt(q);ok((R>=0n)===(x>=T),"same label");scoreTests++;return R;});
 const S=pts.map(x=>{let r=md(x);ok(r!==0n,"nonzero modular denom");return pow(r,P-2n);});
 function test(X,Y){const d=Math.min(X.length,Y.length);ok(rk(X.slice(0,d).map(x=>Y.slice(0,d).map(y=>S[x|y]))),"all reciprocal ranks");mat++;}
 for(let V=0;V<N;V++){
  let A=U.filter(x=>(x&V)===x),B=U.filter(x=>(x&V)===0);test(A,B);cuts++;
  for(let i=0;i<=wt(V);i++)for(let j=0;j<=n-wt(V);j++)test(A.filter(x=>wt(x)===i),B.filter(x=>wt(x)===j));
 }
}
console.log({cuts,mat,scoreTests});