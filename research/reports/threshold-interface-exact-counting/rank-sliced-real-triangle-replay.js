"use strict";
function replay(){
let seed=406526173;
const random=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const sgn=x=>x===0n?0:x<0n?-1:1;
const cmp=(x,y)=>sgn(x[0]-y[0])||x[1]-y[1];
const dot=(p,w,b)=>p.reduce((a,x,i)=>a+x*w[i],b);
const out={fixtures:0,pairs:0,signs:0,ties:0,crossings:0,zeroCells:0,boundaryFaces:0,far:0,fringe:0,positive:0,negative:0,tuples:0};
for(let f=0;f<120;f++){
 const n=2+random(6),m=2+random(8),r=1+random(4),rank=f%4;
 const scale=f%5===0?1n<<124n:1n;
 const val=()=>BigInt(random(7)-3), table=(d,e,fn)=>arr(d,()=>arr(e,fn));
 const gates=arr(r,()=>({A:table(n,m,()=>val()*scale),B:table(m,n,()=>val()*scale),
 X:table(n,m,()=>arr(rank,()=>val()*scale)),Y:table(m,n,()=>arr(rank,val)),weak:random(2)===1}));
 const keys=gates.map(g=>arr(n,i=>arr(n,j=>arr(m,k=>[dot(g.X[i][k],g.Y[k][j],g.A[i][k]+g.B[k][j]),k]))));
 const truth=arr(1<<r,()=>random(7)<3);
 const top=bits=>+truth[bits.reduce((a,x,i)=>a+(x?1<<i:0),0)];
 const labels=new Map(), id=(h,i,j,k,p)=>[h,i,j,k,p].join(), get=(...x)=>labels.get(id(...x));
 for(let h=0;h<r;h++)for(let k=0;k<m;k++)for(let p=0;p<m;p++){
   const g=gates[h], D=2+2*rank, chunk=1+(h+k+p+f)%4;
   for(let i0=0;i0<n;i0+=chunk){
    const pts=arr(Math.min(chunk,n-i0),d=>{const i=i0+d;return [g.A[i][k]-g.A[i][p],...g.X[i][k],...g.X[i][p],BigInt(i)];});
    const lo=arr(D,t=>pts.reduce((a,x)=>x[t]<a?x[t]:a,pts[0][t]));
    const hi=arr(D,t=>pts.reduce((a,x)=>x[t]>a?x[t]:a,pts[0][t]));
    const base=lo.map(x=>x-1n);
    const vs=pts.length===1?pts:[base,...arr(D,t=>base.map((x,z)=>x+(z===t?BigInt(D)*(hi[t]-lo[t]+2n):0n)))];
    for(let j=0;j<n;j++){
      const weights=[1n,...g.Y[k][j],...g.Y[p][j].map(x=>-x),0n], offset=g.B[k][j]-g.B[p][j];
      const signs=vs.map(v=>sgn(dot(v,weights,offset)));
      const cross=signs.includes(-1)&&signs.includes(1), uniform=signs.find(x=>x!==0)??0;
      out.crossings+=+cross;out.zeroCells+=+(!cross&&uniform===0);out.boundaryFaces+=+(!cross&&uniform!==0&&signs.includes(0));
      for(let z=0;z<pts.length;z++){
       const i=i0+z, actual=sgn(keys[h][i][j][k][0]-keys[h][i][j][p][0]);
       if(sgn(dot(pts[z],weights,offset))!==actual||(!cross&&uniform!==actual))throw Error("simplex sign");
       out.signs++;out.ties+=+(actual===0&&k!==p);labels.set(id(h,i,j,k,p),[cross,actual||k-p]);
      }
    }
   }
 }
 const landmarks=arr(m,k=>k).filter(k=>(k+f)%3===0);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const boundary=gates.map((g,h)=>[keys[h][i][j][random(m)][0]+scale*BigInt(random(3)-1),g.weak?m:-1]);
   const literal=arr(m,k=>arr(r,h=>cmp(keys[h][i][j][k],boundary[h])<0));
   const lo=arr(r,h=>landmarks.filter(k=>literal[k][h]).sort((a,b)=>cmp(keys[h][i][j][b],keys[h][i][j][a]))[0]??-1);
   const hi=arr(r,h=>landmarks.filter(k=>!literal[k][h]).sort((a,b)=>cmp(keys[h][i][j][a],keys[h][i][j][b]))[0]??m);
   let far=0,fringe=0,repair=0,direct=0;
   for(let k=0;k<m;k++){
    const cells=arr(r,h=>lo[h]<0?[false,1]:get(h,i,j,k,lo[h]));
    const approx=cells.map(c=>c[1]<=0);
    if(cells.some(c=>c[0])){fringe+=top(approx);out.fringe++;}else{far+=top(approx);out.far++;}
    const wrong=literal[k].findIndex((x,h)=>x!==approx[h]);
    for(let h=0;h<r;h++){
     const gap=(lo[h]<0||get(h,i,j,k,lo[h])[1]>0)&&(hi[h]===m||get(h,i,j,k,hi[h])[1]<0);
     if(!gap&&literal[k][h]!==approx[h])throw Error("gap");
     if(gap&&wrong===h){const delta=top(literal[k])-top(approx);repair+=delta;out.positive+=+(delta>0);out.negative+=+(delta<0);}
    }
    direct+=top(literal[k]);
   }
   if(far+fringe+repair!==direct)throw Error("count");
   for(let h=0;h<r;h++){
    const active=arr(m,k=>k).filter(k=>(lo[h]<0||get(h,i,j,k,lo[h])[1]>0)&&(hi[h]===m||get(h,i,j,k,hi[h])[1]<0));
    let first=0,second=0;
    for(const k of active)for(const p of active)if(get(h,i,j,p,k)[1]<0){
     first++;for(const q of active){second+=+(get(h,i,j,q,k)[1]<0);out.tuples++;}
    }
    if(first!==active.reduce((a,_,k)=>a+k,0)||second!==active.reduce((a,_,k)=>a+k*k,0))throw Error("scalar moments");
   }
   out.pairs++;
 }
 out.fixtures++;
}
return out;
}
console.log(JSON.stringify(replay()));
