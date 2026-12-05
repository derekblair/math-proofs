const S=4000,F=7988, A=[0,1,2], B=[3,4,5], L=[0,0,0,0,0,0],R=[S,S,3200,S,S,S], counts=[0,0,0,0],zeros=[];
const min=Math.min,max=Math.max;
function W(a,b,c,limit){
 if(limit<0)return false;
 const x=max(a,b,c),z=min(a,b,c),y=a+b+c-x-z,g=x*y+z*(x+y);
 return x*y>=z*(x+y)?x+y<=limit:g*g<=4*x*y*z*limit;
}
function pick(l,r){
 const h=l.map(a=>S-a);
 for(let k=0;k<8;k++){
   let x=S+r[2],y=S+min(r[3],r[4],r[5]);for(let i=0;i<3;i++){if(k&(1<<i))x+=min(r[i],h[i+3]);else y+=min(r[i+3],h[i]);}
   if(x<=F&&y<=F)return 0;
 }
 for(const u of [2,3,4,5]){
   const p=u<3?u:u-3,src=u<3?A:B,tgt=u<3?B:A,I=A.filter(i=>i!==p);
   const [x,y]=I.map(i=>min(r[u],h[src[i]])),[Q,R]=I.map(i=>h[tgt[i]]),z=min(r[u],h[tgt[p]]),cap=F-S+l[u];
   if(W(Q,R,z,cap)&&((W(Q,R,x,cap)&&W(x,R,y,cap))||(W(Q,R,y,cap)&&W(Q,y,x,cap))))return 1;
   if(u!==5){
    const e=min(S,Q+R), rr=I.map(i=>r[tgt[i]]);
    const scan=u===2?min(z,...rr):min(z,r[2]);
    if(e+scan<=cap&&((e+min(rr[0],x)<=cap&&W(x,R,y,cap))||(e+min(rr[1],y)<=cap&&W(Q,y,x,cap))))return 1;
   }
 }
 for(const i of A){
  const js=A.filter(j=>j!==i),
    [x,y]=js.map(j=>i===2||j===2?min(r[i],h[j]):h[j]),
    [z,w]=js.map(j=>min(r[i+3],h[j+3])),n=min(S,h[i]+h[i+3]),cap=F-n;
  if((W(x,w,y,cap)&&W(x,w,z,cap))||(W(y,z,x,cap)&&W(y,z,w,cap)))return 2;
  const e=min(S,x+r[js[0]],z+r[js[0]+3],x+z)+min(S,y+r[js[1]],w+r[js[1]+3],y+w);
  if(e<=cap)return 3;
 }
 return -1;
}
let nodes=0,maxDepth=0,minBox=S;
function rec(l,r,depth){
 nodes++;maxDepth=max(maxDepth,depth);
 const k=pick(l,r);if(k>=0){counts[k]++;return;}
 let j=0;for(let i=1;i<6;i++)if(r[i]-l[i]>r[j]-l[j])j=i;
 const size=r[j]-l[j];minBox=min(minBox,size);
 if(size<8){zeros.push([l,r]);return;}
 const t=(l[j]+r[j])>>1,jlo=l.slice(),jhi=r.slice();jlo[j]=t;jhi[j]=t;
 rec(l,jhi,depth+1);rec(jlo,r,depth+1);
}
rec(L,R,0);
if(nodes!==15771||maxDepth!==29||counts.join()!=="2590,4869,381,46"||zeros.length)throw Error(JSON.stringify(zeros.slice(0,3)));console.log(JSON.stringify({nodes,maxDepth,minBox,counts,failed:zeros.length}));
