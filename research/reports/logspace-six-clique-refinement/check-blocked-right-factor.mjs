// Exact block-contraction test and role-size/time-space integer checks.
let seed=8092026, fixtures=0, dotProducts=0, blockProducts=0, bounds=0;
const seq=n=>Array.from({length:n},(_,i)=>i);
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return(seed>>>8)%n}
const matrix=(m,n)=>seq(m).map(()=>seq(n).map(()=>rnd(5)-2));
for(let sample=0;sample<1600;sample++){
  const E=1+rnd(15),F=1+rnd(19),r1=1+rnd(21),r2=1+rnd(23),B=1+rnd(7);
  const a=matrix(E,r1),b=matrix(r1,F),c=matrix(E,r2),d=matrix(r2,F),w=matrix(E,F),L=seq(E).map(()=>rnd(5)-2);
  let literal=0;
  for(let e=0;e<E;e++)for(let f=0;f<F;f++){
    literal+=L[e]*w[e][f]*a[e].reduce((z,x,j)=>z+x*b[j][f],0)*
      c[e].reduce((z,x,j)=>z+x*d[j][f],0);
    dotProducts+=2;
  }
  let blocked=0;
  for(let I=0;I<E;I+=B)for(let J=0;J<F;J+=B){
    const h=Math.min(B,E-I),l=Math.min(B,F-J);
    function block(U,V,r){
      const out=seq(h).map(()=>seq(l).map(()=>0));
      for(let K=0;K<r;K+=B){
        for(let a=0;a<h;a++)for(let b=0;b<l;b++)for(let s=K;s<Math.min(K+B,r);s++)
          out[a][b]+=U[I+a][s]*V[s][J+b];
        blockProducts++;
      }
      return out;
    }
    const p=block(a,b,r1),q=block(c,d,r2);
    for(let i=0;i<h;i++)for(let j=0;j<l;j++)
      blocked+=L[I+i]*w[I+i][J+j]*p[i][j]*q[i][j];
  }
  if(literal!==blocked)throw Error("blocked right factor");
  fixtures++;
}
const ceil=(x,y)=>Math.floor((x+y-1)/y),
      size=a=>4*a+ceil(289*a,880)+ceil(a,11);
for(let k=6;k<=10000;k++){
  let lo=0,hi=Math.floor(k/4)+1;
  while(lo+1<hi){const mid=(lo+hi)>>1;if(size(mid)<=k)lo=mid;else hi=mid;}
  const a=lo,e=ceil(289*a,880),f=ceil(a,11);
  if(size(a)>k||size(a+1)<=k||a<Math.floor(k/6)||880*e<289*a||11*f<a)
    throw Error("fixed-role exponent");
  bounds++;
}
if ((2n*575n+296n*11n)*10n>=7n*11n*575n || 501n*5n<=4n*575n ||
    19805n**493n<=10000n**493n*2n**486n || 16n*1000n>=33n*493n)
  throw Error("certified tradeoff");
if(fixtures!==1600||dotProducts!==249854||blockProducts!==537328||bounds!==9995)throw Error('fixture coverage');
console.log({fixtures,dotProducts,blockProducts,bounds});
