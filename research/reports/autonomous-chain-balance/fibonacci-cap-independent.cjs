
const check=(ok)=>{if(!ok)throw Error("audit failed")};
const slope=(g,[a,b])=>g[0]*b+g[1]*a;
function coverByBreakpoints(groups){
 const cuts=[[0,1],[1,1]];
 for(const G of groups)for(const [a,b] of G)if(b){const sg=Math.sign(b),p=-a*sg,q=b*sg;if(p>0&&p<q)cuts.push([p,q]);}
 cuts.sort(([a,b],[c,d])=>a*d-b*c);
 const passed=q=>groups.some(g=>g.every(f=>slope(f,q)>=0));
 let m=0;
 for(let i=1;i<cuts.length;i++){const [a,b]=cuts[i-1],[c,d]=cuts[i];if(a*d===b*c)continue;check(passed([a*d+b*c,2*b*d]));m++}
 // Finite union of closed intervals: covering every open gap covers its endpoints.
 check(m>0);return m;
}
function audit(n){
 const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);const M=1<<n,N=pairs.length;
 let c=0,ports=0,cells=0,extensions=0;
 const all=M-1,up=new Int32Array(n),down=new Int32Array(n),cur=new Int8Array(n),ind=new Int8Array(n);
 const Epair=new Int32Array(N),Lp=new Int32Array(n*N),e=new Int32Array(n);
 for(let mask=0;mask<1<<N;mask++){
  up.fill(0);down.fill(0);for(let p=0;p<N;p++)if(mask>>p&1){const [i,j]=pairs[p];up[i]|=1<<j;down[j]|=1<<i}
  let legal=true;for(let i=0;i<n&&legal;i++)for(let b=up[i];b;b&=b-1)if(up[31-Math.clz32(b&-b)]&~up[i]){legal=false;break}
  if(!legal)continue;c++;Epair.fill(0);Lp.fill(0);e.fill(0);let E=0;
  function go(U,k){if(U===all){E++;const a=cur[n-1];e[a]++;for(let j=0;j<N;j++){const [x,y]=pairs[j];if(ind[x]<ind[y]){Epair[j]++;Lp[a*N+j]++;}}return;}
   for(let b=all^U;b;b&=b-1){const z=b&-b,i=31-Math.clz32(z);if(!(down[i]&~U)){cur[k]=i;ind[i]=k;go(U|z,k+1);}}
  }
  go(0,0);extensions+=E;
  for(let a=0;a<n;a++)if(!up[a]){
   ports++;check(e[a]>0);const Q=e[a];
   const g=[[[ -2*Q,E-Q]],[[Q,-2*E-Q]],[[4*Q-3*E,2*Q-2*E]]];
   const mult=(a,b)=>[3*a+2*b,2*a+b];
   for(let p=0;p<N;p++){const C=Epair[p],L=Lp[a*N+p];if(C&&C<E)g.push([mult(3*C-E,3*L-Q),mult(2*E-3*C,2*Q-3*L)]);}
   cells+=coverByBreakpoints(g);
  }
 }
 return {n,c,ports,cells,extensions};
}
const r=[];for(let n=1;n<=7;n++)r.push(audit(n));
check(r.map(x=>x.c).join(",")==="1,2,7,40,357,4824,96428");
check(r.map(x=>x.ports).join(",")==="1,3,13,86,860,12775,277251");
console.log(JSON.stringify(r));
