
function decompCells(n,Q,R,f,g){let E=Q.concat(R),e=[0,n-1],ei=E.length,fi=ei+1,gi=ei+2;E.push(e,f,g);let A=Array.from({length:n},()=>[]);E.forEach(([u,v],i)=>{A[u].push([v,i]);A[v].push([u,i]);});if(A.some(x=>x.length!==4))throw Error('not 4-reg');let C=[0,0,0,0],full=(1<<n)-1;
 function go(v,seen,used){if(seen===full){if(v!==n-1)return;let U=used|1n<<BigInt(ei),adj=Array.from({length:n},()=>[]);E.forEach(([a,b],i)=>{if(!(U>>BigInt(i)&1n)){adj[a].push(b);adj[b].push(a);}});if(adj.some(x=>x.length!==2))throw Error('degree');let q=[0],S=new Set(q);for(let u of q)for(let w of adj[u])if(!S.has(w)){S.add(w);q.push(w);}if(S.size===n)C[Number(U>>BigInt(fi)&1n)+2*Number(U>>BigInt(gi)&1n)]++;return;}
 for(let [w,i]of A[v])if(i!==ei&&!(seen>>w&1)&&(w!==n-1||seen===(full^(1<<(n-1)))))go(w,seen|1<<w,used|1n<<BigInt(i));}
 go(0,1,0n);return C;}

function audit(){
let seed=15351,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,tests=0,total=0,second=0,mixed=0;for(let n=6;n<=14;n++)for(let r=0;r<2000&&tests<1000;r++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]];}let k=2+Math.floor(rnd()*(n-3)),P=[a.slice(0,k),a.slice(k)],U=P.flatMap(p=>[p[0],p.at(-1)]);if(U.includes(0)||U.includes(n-1))continue;let Q=Array.from({length:n-1},(_,i)=>[i,i+1]),R=P.flatMap(p=>p.slice(1).map((v,i)=>[p[i],v]));if(R.some(([u,v])=>Math.abs(u-v)===1))continue;let f=[U[0],U[2]],g=[U[1],U[3]],C=decompCells(n,Q,R,f,g);if(!C[0]||!C.every(x=>x%2===C[0]%2))throw Error('four cells');if(C[0]>=2)second++;else{if(!C[1]||!C[2])throw Error('mixed witness');mixed++;}tests++;total+=C.reduce((a,b)=>a+b,0);}
return {tests,total,second,mixed};
}
console.log(JSON.stringify(audit()));