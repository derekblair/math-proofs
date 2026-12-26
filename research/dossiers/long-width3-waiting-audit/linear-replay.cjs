'use strict';
function linearAudit(text){
 const zs=JSON.parse(text.replace(/\d+/g,x=>'"'+x+'"'));
 const must=(p,m)=>{if(!p)throw Error(m)};
 function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);must(b!==0n,'divisor');if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const sum=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), neg=x=>[-x[0],x[1]], diff=(x,y)=>sum(x,neg(y)), inv=x=>Q(x[1],x[0]), less=(x,y)=>x[0]*y[1]<y[0]*x[1];
 const O=Q(0),I=Q(1),half=Q(1,2),add=(...x)=>x.reduce(sum,O);
 function pow(x,n){return Q(x[0]**BigInt(n),x[1]**BigInt(n))}
 const vars=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>i===j?I:O));
 const [r,B,z,U,V,L,M,C,G]=vars;
 const scale=(s,x)=>x.map(v=>mul(s,v)), plus=(...x)=>vars[0].map((_,i)=>add(...x.map(v=>v[i]))), sub=(x,y)=>plus(x,scale(Q(-1),y)), n=plus(r,B,U,V), f=scale(Q(1,3),n);
 function rows([h,k,j,ix],[[d,D],[e,E],[a,A]]){
  const hz=scale(Q(h),z), proper=sub(B,hz), delta=plus(r,hz);
  const rr=[proper,sub(U,L),sub(V,M),sub(z,scale(diff(diff(I,D),E),r)),sub(scale(diff(diff(I,d),e),r),z)];
  rr.push(sub(f,plus(U,scale(mul(d,sum(I,e)),r),scale(d,sub(V,M)))));
  rr.push(sub(f,plus(V,scale(mul(e,sum(I,d)),r),scale(e,sub(U,L)))));
  rr.push(plus(f,scale(Q(-1),B),C,scale(Q(-1),M)),plus(f,scale(Q(-1),B),G,scale(Q(-1),L)),sub(B,scale(Q(2),plus(C,G))));
  rr.push(sub(scale(D,plus(U,C,scale(A,r))),scale(diff(I,A),U)));
  rr.push(sub(scale(E,plus(V,G,scale(diff(I,a),r))),scale(a,V)));
  const smallX=sub(sub(f,scale(a,delta)),U);rr.push(smallX);
  if(k){
   function side(len,p,x,Y,X){
    const c=Q(len+1,2*h), pB=scale(c,proper), hZ=scale(Q(len,2),z), q=diff(I,p);
    rr.push(plus(pB,hZ,scale(Q(-1),Y)),plus(scale(diff(I,x),sub(pB,Y)),scale(x,z)));
    const ss=add(...Array.from({length:len},(_,i)=>mul(pow(x,i),pow(q,len-1-i))));
    rr.push(sub(scale(mul(p,ss),plus(Y,scale(x,r))),scale(pow(q,len),X)));
    return scale(inv(c),sub(Y,hZ));
   }
   const X=side(h-k,D,A,C,U),Y=side(h-j,E,diff(I,a),G,V);
   if(h<=4)rr.push(sub(smallX,X),sub(sub(proper,X),Y));
   if(ix!==null)rr.push(sub(G,z),sub(C,scale(Q(1,3),z)),sub(sub(B,scale(Q(2),z)),scale(Q(3),C)),sub(scale(Q(32),z),scale(Q(ix),n)),sub(scale(Q(ix+1),n),scale(Q(32),z)),sub(scale(Q(32),M),scale(Q(ix),V)));
  }
  return rr;
 }
 const roster=[[11,0,0,null]];
 for(let h=5;h<=10;h++)for(let k=1;k<h;k++)roster.push([h,k,h-k,null]);
 for(let h=2;h<=4;h++)for(let k=1;k<h;k++)for(let j=1;j<h;j++)if(k+j>=h){
  if(h===3&&k===2&&j===1)for(let i=0;i<5;i++)roster.push([h,k,j,i]);else roster.push([h,k,j,null]);
 }
 must(Array.isArray(zs)&&zs.length===roster.length&&zs.length===54,'roots');
 const out={roots:0,terminal:0,discard:0,subdivisions:0,negativeColumns:0,groups:[0,0,0]};
 function root([h,k,j]){
  let A=k?[Q(1,h),Q(h-1,h)]:[O,I];
  if(h<=4&&k+j===h)A=[Q(j,h),Q(j,h)];
  if(h===3&&k===2&&j===2)A=[half,half];
  return [[O,I],[O,I],A];
 }
 function verify(c,b,node,g){
  if(node==='0'){must(less(I,sum(b[0][0],b[1][0])),'discard');out.discard++;return}
  must(Array.isArray(node),'tree');
  if(node.length===2){
   let j=0;for(let i=1;i<3;i++)if(less(diff(b[j][1],b[j][0]),diff(b[i][1],b[i][0])))j=i;
   const [lo,hi]=b[j],m=mul(sum(lo,hi),half);out.subdivisions++;
   for(let i=0;i<2;i++){const next=b.slice();next[j]=i===0?[lo,m]:[m,hi];verify(c,next,node[i],g)}
   return;
  }
  const w=node.map(x=>{must(typeof x==='string'&&/^\d+$/.test(x),'integer weight');return BigInt(x)}),R=rows(c,b);
  must(R.length===w.length,'row count');
  for(let col=0;col<9;col++){
   let total=O;for(let i=0;i<R.length;i++)if(w[i])total=sum(total,mul(Q(w[i]),R[i][col]));
   must(total[0]<0n,'nonnegative column');out.negativeColumns++;
  }
  out.terminal++;out.groups[g]++;
 }
 for(let i=0;i<roster.length;i++){out.roots++;verify(roster[i],root(roster[i]),zs[i],i===0?0:roster[i][0]>=5?1:2)}
 return out;
}

if(require.main===module){
 const fs=require('node:fs'),crypto=require('node:crypto');
 const raw=fs.readFileSync(process.argv[2]);
 const got=crypto.createHash('sha1').update('blob '+raw.length+'\x00').update(raw).digest('hex');
 if(got!=='7bca18c8f237ed967149c1ad730592eaca9fa3e4')throw Error('unexpected Git blob');
 console.log(JSON.stringify(linearAudit(raw.toString('utf8'))));
}
