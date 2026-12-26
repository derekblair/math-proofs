function comb(n,r){const out=[];function rec(i,a){if(a.length===r){out.push(a.slice());return}for(let j=i;j<=n-(r-a.length);j++){a.push(j);rec(j+1,a);a.pop()}}rec(0,[]);return out}
let checks=0;
for(let k=3;k<=7;k++){
 let T=Array.from({length:k},(_,i)=>i),pairs=comb(k,2),outs=comb(2*k,k+1),n=k+outs.length;
 let C=[];for(let j=0;j<2*k;j++)for(let p of pairs)C.push({j,p});
 let N=n+C.length,nb=Array(N).fill(0n),bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
 for(let i=0;i<N;i++)nb[i]=bits[i];let add=(i,j)=>{nb[i]|=bits[j];nb[j]|=bits[i]};
 for(let i=0;i<C.length;i++){let {j,p}=C[i];for(let x of p)add(n+i,x);for(let x=0;x<outs.length;x++)if(outs[x].includes(j))add(n+i,k+x);for(let q=0;q<i;q++)add(n+i,n+q)}
 let all=(1n<<BigInt(N))-1n,Tmask=(1n<<BigInt(k))-1n,cover=0n;
 for(let j=0;j<k;j++){let p=[j,(j+1)%k].sort((a,b)=>a-b);let i=C.findIndex(e=>e.j===j&&e.p[0]===p[0]&&e.p[1]===p[1]);cover|=nb[n+i]}
 if(cover!==all)throw Error('cover');
 for(let t=0;t<k;t++)for(let S of comb(2*k,t)){let u=outs.filter(A=>A.every(i=>!S.includes(i))).length;if(t+u<k)throw Error('lower');checks++}
 for(let a=0;a<N;a++)for(let b=a+1;b<N;b++){if(!(nb[a]&nb[b]))throw Error('pair');checks++}
 let Cmask=all^((1n<<BigInt(n))-1n);
 for(let a=0;a<N;a++){let w=nb[a]&Cmask,hits=0;while(w){hits++;w&=w-1n;}if(k*hits<2*C.length)throw Error('frac');checks++}
 for(let a=0;a<N;a++){let w=nb[a]&Tmask,hits=0;while(w){hits++;w&=w-1n;}if(hits>2)throw Error('dual');checks++}
 if(k<=5)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(a<k&&c>=k){if(!(nb[a]&nb[b]&nb[c]))throw Error('mixed');checks++}
 if(k===3){
   for(let D of comb(N,2)){if((nb[D[0]]|nb[D[1]])===all)throw Error('literal gamma');checks++}
   for(let S of comb(N,4)){let common=false;for(let tri of comb(4,3))if(nb[S[tri[0]]]&nb[S[tri[1]]]&nb[S[tri[2]]]){common=true;break}if(!common)throw Error('literal rho2');checks++}
 }
 console.log({k,N,centers:C.length,outs:outs.length});
}
console.log('checks',checks);
