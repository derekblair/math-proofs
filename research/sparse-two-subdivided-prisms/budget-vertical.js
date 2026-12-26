const S=4000,F=7988, A=[0,1,2], B=[3,4,5], L=[0,0,0,0,0,0,0],R=[S,S,S,S,S,S,S], counts=[0,0,0,0,0,0],zeros=[];
const min=Math.min,max=Math.max;
function W(a,b,c,limit){
 if(limit<0)return false;
 const x=max(a,b,c),z=min(a,b,c),y=a+b+c-x-z,g=x*y+z*(x+y);
 return x*y>=z*(x+y)?x+y<=limit:g*g<=4*x*y*z*limit;
}
function pick(l,r){
 const h=l.map(a=>S-a);
 if(r[2]<=400&&r[5]<=400) return 5;
 for(let k=0;k<4;k++){let x=S+min(r[0],r[1],r[2]),y=S+min(r[3],r[4],r[5]);
  for(let i=0;i<2;i++){if(k&(1<<i))x+=min(r[i],h[i+3]);else y+=min(r[i+3],h[i]);}
  if(x+min(r[2],h[6])<=F && y+min(r[5],h[6])<=F)return 0;
  if(max(l[2],l[5])>=400 && ((x+h[5]<=F&&y<=F)||(x<=F&&y+h[2]<=F)))return 0;
 }
 let cap=F-S+l[6],x=min(h[2],r[6]),y=min(h[5],r[6]);
 if(W(h[0],h[1],x,cap)&&W(h[3],h[4],y,cap)&&
 ((W(h[0],h[1],h[3],cap)&&W(h[3],h[4],h[1],cap))||(W(h[0],h[1],h[4],cap)&&W(h[3],h[4],h[0],cap))))return 4;
 if(max(l[2],l[5])<400)return -1;
 for(let u=0;u<6;u++){
  const p=u<3?u:u-3,src=u<3?A:B,tgt=u<3?B:A,I=A.filter(i=>i!==p);
  const [x,y]=I.map(i=>min(r[u],h[src[i]])),[Q,R]=I.map(i=>h[tgt[i]]),z=p===2?h[tgt[p]]:min(r[u],h[tgt[p]]),cap=F-S+l[u];
  if(W(Q,R,z,cap)&&((W(Q,R,x,cap)&&W(x,R,y,cap))||(W(Q,R,y,cap)&&W(Q,y,x,cap))))return 1;
  const e=min(S,Q+R), rr=I.map(i=>r[tgt[i]]);
  if(e+min(z,...rr)<=cap&&((I[0]!==2&&e+min(rr[0],x)<=cap&&W(x,R,y,cap))||(I[1]!==2&&e+min(rr[1],y)<=cap&&W(Q,y,x,cap))))return 1;
 }
 for(const i of [0,1]){
  const js=A.filter(j=>j!==i),
   [x,y]=js.map(j=>min(r[i],h[j])),
   [z,w]=js.map(j=>min(r[i+3],h[j+3])),n=min(S,h[i]+h[i+3]),cap=F-n;
  if((W(x,w,y,cap)&&W(x,w,z,cap))||(W(y,z,x,cap)&&W(y,z,w,cap)))return 2;
  const e=min(S,x+r[js[0]],z+r[js[0]+3],x+z)+(y+w);
  if(e<=cap)return 3;
 }
 return -1;
}
let nodes=0,maxDepth=0,minBox=S;
function rec(l,r,depth){
 nodes++;maxDepth=max(maxDepth,depth);
 const k=pick(l,r);if(k>=0){counts[k]++;return;}
 let j=0;for(let i=1;i<7;i++)if(r[i]-l[i]>r[j]-l[j])j=i;
 const size=r[j]-l[j];minBox=min(minBox,size);
 if(size<8){zeros.push([l,r]);return;}
 const t=(l[j]+r[j])>>1,jlo=l.slice(),jhi=r.slice();jlo[j]=t;jhi[j]=t;
 rec(l,jhi,depth+1);rec(jlo,r,depth+1);
}
rec(L,R,0);
if(nodes!==120827||maxDepth!==34||counts.join()!=="24361,28381,3999,185,3488,0"||zeros.length)throw Error(JSON.stringify(zeros.slice(0,3)));console.log(JSON.stringify({nodes,maxDepth,minBox,counts,failed:zeros.length}));
