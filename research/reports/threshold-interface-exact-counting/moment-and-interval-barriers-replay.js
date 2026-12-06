const O=(v,s)=>{if(!v)throw Error(s)}, b=(x,i)=>(x>>>i)&1;
function w(x){let s=0;for(;x;x&=x-1)s++;return s}
function C(n,k){let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a}
let cases=0, powers=0, literal=0, eig=0, ortho=0, labels=0;
for(let h=1;h<=8;h++)for(let J of [false,...(h<=4?[true]:[])]){
 const n=J?2*h:h,N=1<<n, vs=[], target=J?Array.from({length:h},(_,i)=>1<<(2*i)).reduce((a,c)=>a+c,0):N-1;
 for(let x=0;x<N;x++)if(!J||w(x)===h){
   let p=w(x)%2?-1:1;
   if(J){let s=0,z=0,c=0;p=1;
    for(let j=0;j<h;j++){let a=b(x,2*j),d=b(x,2*j+1);p*=a-d;s+=a;z+=3**j*(a+d);c+=3**j;}
    let q=Number(z>=c)-Number(z>=c+1);
    for(let j=1;j<=h;j++)q+=2*(j%2?-1:1)*(Number((h+1)*(z-c)+s>=j)-Number(z>=c+1));
    O(p===(h%2?-q:q),"gating");literal++;
   }
   let a=-2*w(x^target);vs.push([x,a+p,a-p]);
 }
 O(vs.filter(x=>x[1]>=0).length+vs.filter(x=>x[2]>=0).length===1,"unique");
 for(let z=0;z<N;z++){
   let free=J?Array.from({length:h},(_,i)=>+(((z>>>(2*i))&3)===0)).reduce((a,c)=>a+c,0):n-w(z);
   if(!free)continue;
   let M=new Map();
   for(let [x,u,v] of vs){let k=x&z;if(!M.has(k))M.set(k,Array(free+1).fill(0n));let a=M.get(k);for(let j=0;j<=free;j++)a[j]+=BigInt(u)**BigInt(j)-BigInt(v)**BigInt(j);}
   for(let a of M.values()){O(a.every(t=>t===0n),"conditional powers");cases++;powers+=a.length;}
 }
}
for(let m=1;m<=3;m++){
 const n=4*m+1,k=2*m,X=Array.from({length:1<<n},(_,x)=>x).filter(x=>w(x)===k);
 function v(x){let a=1;for(let i=0;i<k;i++)a*=b(x,2*i)-b(x,2*i+1);return a}
 const P=X.filter(v), l=(m%2?1:-1)*C(2*m,m), f=(x,z)=>w(x&z)<m?1:-1;
 for(let y=0;y<1<<n;y++)if(w(y)===k-1){O(P.filter(p=>(p&y)===y).reduce((a,z)=>a+v(z),0)===0,"incidence");ortho++;}
 for(let x of X){O(P.reduce((a,z)=>a+f(x,z)*v(z),0)===l*v(x),"harmonic eig");eig++;}
 for(let j=1;j<Math.min(X.length,100);j++){let d=X.reduce((a,x)=>a+Number(f(x,X[j-1])!==f(x,X[j])),0);O(d>0,"true flips");labels+=d;}
}
console.log({cases,powers,literal,eig,ortho,labels});