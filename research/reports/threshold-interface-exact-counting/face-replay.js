
function finiteField(m){
 const irr={2:7,3:11,4:19,5:37,6:67,7:131,8:283}[m],q=1<<m;
 function mul(a,b){let r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&q)a^=irr;}
 return r;}
 return {q,mul};
}
function audit(m,n) {
 const {q,mul}=finiteField(m);if(n>q)throw Error("not enough x");
 const cube=Array.from({length:n},(_,i)=>mul(mul(i,i),i));
 const v=cube.map((z,i)=>1 | (i<<1) | (z<<(1+m)));
 let testedSets=0;
 function rec(start,k,c){
  if(k===0){if(c===0)throw Error("moment failure");testedSets++;return;}
  for(let i=start;i<=n-k;i++)rec(i+1,k-1,c^v[i]);
 }
 for(const k of [1,2,3,4])if(k<=n)rec(0,k,0);
 const unit=(x)=>{let z=0;for(;x;x&=x-1)z^=1;return 1-2*z;};
 const signs=Array.from({length:2*q*q},(_,t)=>v.map(x=>unit(x&t)));
 const patterns=Array(n).fill(0);
 let facePairs=0,min=1;
 function walk(i){
  if(i<n){for(let p=0;p<6;p++){patterns[i]=p;walk(i+1);}return;}
  const k=patterns.filter(x=>x>=2).length;
  if(!patterns.some(x=>x===3||x===4))return;
  let count=0;
  const z=patterns.map(x=>x>=2?[0,(x-2)<2?1:-1,(x-2)%2===0?1:-1]:[x===0?1:-1,0,0]);
  for(const s of signs){
   let a=0,b=0,w=0;
   for(let j=0;j<n;j++){w+=s[j]*z[j][0];a+=s[j]*z[j][1];b+=s[j]*z[j][2];}
   if(a!==b&&Math.abs(a)<=4*Math.sqrt(k)&&Math.abs(b)<=4*Math.sqrt(k)&&Math.abs(w)<=4*Math.sqrt(n))count++;
  }
  if(48*count<7*signs.length)throw Error("Chebyshev bound violation");
  min=Math.min(min,count/signs.length);facePairs++;
 }
 if(n<=6)walk(0);
 return {m,n,testedSets,facePairs,dirs:signs.length,min};
}

console.log(JSON.stringify([audit(2,4),audit(3,6),audit(4,16),audit(5,32)]));
