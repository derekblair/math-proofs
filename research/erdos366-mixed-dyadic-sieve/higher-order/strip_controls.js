"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function Q(a,b=1n){const g=gcd(a,b)*(b<0n?-1n:1n);return[a/g,b/g];}
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
const pow=(a,e)=>a**BigInt(e);
function root(n,e){
  let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/e));
  while(b-a>1n){const c=(a+b)/2n;if(pow(c,e)<=n)a=c;else b=c;}
  return a;
}
function binom(n,k){let p=1n;for(let i=1;i<=k;i++)p=p*BigInt(n-i+1)/BigInt(i);return p;}
function max(q){return q.reduce((a,b)=>cmp(a,b)>0?a:b);}
let strips=0;
const menu = new Set(Object.values(require("./dual.json"))
  .flatMap(cert=>cert.slice(1).map(([label])=>label)).filter(([e,d,s])=>d).map(label=>label.join(",")));
for(const [e,d,s,top] of [[3,8,5,[107n,486n]],[4,2,2,[2n,9n]],[5,5,3,[9n,44n]], ...[...menu].map(key=>key.split(",").map(Number))]){
  const L=BigInt(d*(d+1)/2+s*(d+1)),D=BigInt(s*(d+1)-s*(s-1)/2);
  const beta=Q(BigInt(s),2n*L),gamma=add(Q(L-D,L),mul(Q(BigInt(e)),beta));
  const others=[3,4,5].filter(i=>i!==e);
  const vals=[];
  for(let mask=0;mask<4;mask++){
    const rows=others.filter((v,i)=>(mask>>i)&1),sum=BigInt(rows.reduce((a,b)=>a+b,0));
    vals.push(mul(sub(add(Q(BigInt(rows.length)),gamma),mul(Q(sum),beta)),Q(1n,BigInt(e)+sum)));
  }
  if(top&&cmp(max(vals),top))throw Error("LP maximum");
  for(const C of [1n,33n,10000n])for(const a of [1n,19n,231n])for(const V of [8n,16n,32n,64n]){
    const M=C*pow(a,e)-1n,y=a+V,H=V/8n,U=a+2n*V,den=pow(y,e)*C-M;
    const scaled=1n<<90n;
    function sqrtLow(n,d){return Q(root(n*scaled*scaled/d,2),scaled);}
    const y0=sqrtLow(den,C*C), upper=add(y0,Q(1n,scaled));
    const t=[Q(1n)];
    for(let q=1;q<=d;q++){
      const src=q<=e?Q(C*binom(e,q)*pow(y,e-q),den):Q(0n);
      let sum=Q(0n);for(let j=1;j<q;j++)sum=add(sum,mul(t[j],t[q-j]));
      t.push(mul(Q(1n,2n),sub(src,sum)));
    }
    const P=add(sqrtLow(pow(U,e-1)*V,C),Q(1n,scaled));
    for(let j=0;j<s;j++)for(let h=0n;h<=H;h++){
      let approximation=Q(0n);
      for(let v=0;v<=d-j;v++)approximation=add(approximation,mul(t[v],Q(pow(h,v))));
      const candidate=mul(Q(pow(h,j)),mul(y0,approximation));
      const rigorous=mul(Q(pow(h,j)),sqrtLow(pow(y+h,e)*C-M,C*C));
      const err=mul(P,Q(64n*pow(4n,d+1)*pow(H,d+1),pow(V,d-j+1)));
      if(cmp(sub(candidate,err),rigorous)>0||
         cmp(add(candidate,err),add(rigorous,Q(pow(h,j),scaled)))<0)throw Error("Taylor strip");
      if(cmp(y0,upper)>=0)throw Error("bad exact interval");
      strips++;
    }
  }
  console.log(JSON.stringify({e,d,s,exponent:top?top.join("/"):undefined}));
}
console.log(JSON.stringify({strips}));
