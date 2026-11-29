{
function possibilities(g,sym=false){
 const ans=[];
 for(let k=0;k<=40;k++) {
  const E=g-k;
  if(E%2||(sym&&k%4!==2))continue;
  for(let a=0;a<=k/2;a++) {
   const b=k-a;
   if(sym&&(a%2||b%2))continue;
   if([a,b].some(c=>6*E>2048-8*c))continue;
   const lists=[a,b].map(i=>{
    const Delta=1792-3*k+2*i-5*g;
    if(Delta<0||Delta%2)return [];
    const opp=k-i, U=128-i;
    const vals=[];
    for(let t=-8;t<=8;t++){
     const p=((t%2)+2)%2;
     if(p&&Math.abs(t)>7)continue;
     const cost=(t-2)*(t-3);
     if(!cost||cost>Delta)continue;
     vals.push({t,p,cost,z:(t-2-p)/2});
    }
    const out=[];
    function gen(j,left,W,shift,no,ne) {
     if(j===vals.length){
      if(left)return;
      const odd=E-2*U-2*shift;
      if(odd<no||U-odd<ne)return;
      const pressure=(8*opp-odd)/2;
      if(pressure<0||pressure%(sym?4:2))return;
      if(odd<0||odd>8*opp)return;
      // q=1 is the least possible count at odd sites.
      // Every odd t requires at least |t| retained neighbors, and every even t allows q=0.
      const upperOddIncidence=7*odd;
      if(8*opp>upperOddIncidence+8*(U-odd))return;
      out.push({pressure,fields:W.filter(([,j])=>j),odd,Delta});return;
     }
     const v=vals[j];
     for(let n=0;n*v.cost<=left;n+=(sym?2:1))gen(j+1,left-n*v.cost,W.concat([[v.t,n]]),shift+n*v.z,no+n*v.p,ne+n*(1-v.p));
    }
    gen(0,Delta,[],0,0,0);
    return out;
   });
   if(lists.every(x=>x.length))ans.push({k,split:[a,b],E,profiles:lists});
  }
 }
 return ans;
}

const A=[{case:"1371 normal",sets:possibilities(347)},{case:"1370 even period, normal",sets:possibilities(346,true)}];
for(const x of A)console.log({case:x.case,sets:x.sets.map(z=>[z.k,z.split,z.profiles.map(a=>a.length),z.profiles.map(a=>[...new Set(a.map(b=>b.pressure))].sort((a,b)=>a-b))])});
if(A[0].sets.length!==8||A[1].sets.length!==5)throw Error('unexpected aggregate profiles');
}

