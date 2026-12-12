
const req=x=>{if(!x)throw Error("grid audit failed")};
function pp(x){let n=0;for(;x;x&=x-1)n++;return n}
function mul(a,b,P,q){let y=0;for(;b;b>>=1){if(b&1)y^=a;a<<=1;if(a&q)a^=P;}return y}
function make(n,k,P){
 const q=1<<k,cols=Array.from({length:n},(_,i)=>{const x=i+1;return x|(mul(mul(x,x,P,q),x,P,q)<<k)});
 const pairs=new Set();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=cols[i]^cols[j];req(x!==0&&!cols.includes(x)&&!pairs.has(x));pairs.add(x);}
 req(!cols.includes(0)&&new Set(cols).size===n);
 const signs=new Set();for(let h=0;h<q*q;h++){let r=0;for(let i=0;i<n;i++)r|=(pp(h&cols[i])&1)<<i;signs.add(r);}
 req(signs.size>=1+n+n*(n-1)/2);
 return [...signs];
}
let seed=437113;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const out=[];
for(const [n,t,P] of [[5,3,11],[7,3,11],[9,4,19],[13,4,19],[17,5,37],[24,5,37],[31,5,37]]){
 const full=2**n-1,C=make(n,t,P),sets=[C];
 for(let trial=0;trial<160;trial++){const v=rnd(full+1);if(!C.includes(v)){sets.push(C.map(x=>x^v));break}}
 let checks=0,grids=0,faces=0,mins=Infinity;
 for(const R of sets){
  const H=n;let sepMin=Infinity;
  for(let z=0;z<(n<=7?full:85);z++){
   const x=n<=7?z:rnd(full+1), m=n<=7?full:1;
   for(let j=0;j<m;j++){
    const y=n<=7?j:rnd(full+1);if(x===y)continue;
    const d=pp(x^y);let M2=0,M4=0,S2=0,grid=0;
    for(const a of R){const v=n-2*pp(x^a),w=n-2*pp(y^a),dv=(v-w)/2;
     M2+=dv*dv;M4+=dv**4;S2+=v*v;grid+=Math.abs(dv);
     if(j<2&&z<4){let e=0;for(let h=-H;h<=H;h+=2)if((v>=h)!==(w>=h))e++;req(e===Math.abs(dv));grids++}
    }
    req(M2===R.length*d&&M4===R.length*(3*d*d-2*d)&&S2===R.length*n);
    req(grid>=R.length*Math.sqrt(d/2)/12);checks++;
    sepMin=Math.min(sepMin,grid/(R.length*(n+1)));
   }
  }
  for(let z=0;z<160;z++){
   let I=rnd(full+1),k=pp(I);if(k===0||k>9){I=1<<rnd(n);k=1;}
   const x=rnd(full+1)&(full^I),found=new Set();
   for(const [idx,a] of R.entries()){
    const c=n-k-2*pp((a^x)&(full^I));
    for(let h=-H;h<=H;h+=2){
     const hit=c-k<h&&h<=c+k;
     if(z<12){let pos=false,neg=false;for(let f=I;;f=(f-1)&I){const y=n-2*pp((x|f)^a);pos||=y>=h;neg||=y<h;if(!f)break;}req(hit===(pos&&neg));faces++}
     if(hit)found.add(idx*(n+1)+(h+n)/2);
    }
   }
   req(found.size===R.length*k);
  }
  mins=Math.min(mins,sepMin);
 }
 out.push({n,rows:C.length,cosets:sets.length,checks,grids,faces,minRatio:mins});
}
console.log(JSON.stringify(out));
