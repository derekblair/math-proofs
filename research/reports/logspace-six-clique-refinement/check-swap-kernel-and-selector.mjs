// Exact replay of the swap gadget and of the selector support bound.
let scalar=0, digit=0, selector=0, splits=0;
const seq=n=>Array.from({length:n},(_,i)=>i);
const pair=(x,y,a,b)=>Number(x===a&&y===b);
for(let q=2;q<=9;q++) for(const x of seq(q))for(const y of seq(q))for(const a of seq(q))for(const b of seq(q)){
  let sum=0;
  for(let g=0;g<q;g++)for(let h=g+1;h<q;h++){
    sum+=(pair(g,h,x,y)-pair(h,g,x,y))*(pair(g,h,a,b)-pair(h,g,a,b));
  }
  if(sum!==pair(x,y,a,b)-pair(y,x,a,b))throw Error("local rank");
  scalar++;
}
for(let t=1;t<=3;t++)for(let m=0;m<2**(4*t);m++){
  const d=(j,i)=>(m>>>(j*t+i))&1;
  let base=1,sum=0;
  for(let i=0;i<t;i++)base*=pair(d(0,i),d(1,i),d(2,i),d(3,i));
  for(let s=0;s<2**t;s++){
    let w=1;
    for(let i=0;i<t;i++){
      const a=pair(d(0,i),d(1,i),d(2,i),d(3,i)),b=pair(d(1,i),d(0,i),d(2,i),d(3,i));
      w*=((s>>>i)&1)?b:a-b;
    }
    sum+=w;
  }
  if(sum!==base)throw Error("tensor expansion");
  digit++;
}
for(let t=1;t<=300;t++){
  const target=2n**BigInt(t), choose=[1n];
  for(let j=1;j<=Math.floor(t/11);j++)choose.push(choose[j-1]*BigInt(t-j+1)/BigInt(j));
  let count=0n;
  for(let a=0;a<choose.length;a++)for(let b=0;b<choose.length-a;b++){
    // Compare 2^-t (2^a + 2^b) <= q^-(a+b), q=2^11.
    const product=(2n**BigInt(a)+2n**BigInt(b))*2n**BigInt(11*(a+b));
    if(product<=target){
      if(23*(a+b)>2*t)throw Error("selected threshold");
      count+=choose[a]*choose[b];
    }
    splits++;
  }
  if(count**16n>2n**BigInt(9*t))throw Error("selected-subset upper");
  selector++;
}
if(17n**11n>=2n*16n**11n || (2n*23n+8n*11n)*16n>=9n*11n*23n ||
   19876n**778n<=10000n**778n*2n**771n)throw Error("exponent arithmetic");
if(scalar!==15332||digit!==4368||selector!==300||splits!==41817)throw Error('fixture coverage');
console.log({scalar,digit,selector,splits});
