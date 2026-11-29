function fixture(k) {
 let n=0,a=[], start=Array.from({length:k},()=>n++), p=start.slice(), X=[],Y=[];
 const arc=(u,v,w)=>a.push([u,v,w]);
 for(const z of [0,1]) for(let i=z;i<k;i+=2){
   const j=(i+1)%k,A=n++,B=n++;X[i]=A;Y[i]=B;
   arc(A,B,1);arc(B,A,1);
   for(const [r,M,O] of [[i,A,B],[j,B,A]]){
      const s=n++,t=n++;
      arc(p[r],s,1);
      if(z===0){arc(s,M,2);arc(s,O,1);arc(M,t,1);}
      else {arc(s,M,1);arc(M,t,2);arc(O,t,1);}
      p[r]=t;
   }
 }
 return {n,a,start,p,X,Y};
}
function audit(k) {
 const {n,a,start,p,X,Y}=fixture(k),D=[],V=[];
 const relax=(s,A)=>{ const d=Array(n).fill(Infinity);d[s]=0;for(let t=0;t<n;t++) for(const [u,v,w] of A)d[v]=Math.min(d[v],d[u]+w);return d; };
 for(let i=0;i<k;i++){const s=relax(start[i],a),t=relax(p[i],a.map(([u,v,w])=>[v,u,w]));D.push(s.map(x=>Math.min(x,s[p[i]])));V.push(new Set(s.map((x,v)=>x+t[v]===s[p[i]]?v:-1).filter(x=>x>=0)));if(s[p[i]]!==8)throw new Error("distance "+s[p[i]]);
 const supportArcs=a.filter(([u,v,w])=>s[u]+w+t[v]===s[p[i]]);
 const pp=[...supportArcs.filter(([u])=>u===start[i]).map(([u,v])=>[v,new Set()])], ws=[];
 while(pp.length){const [x,S]=pp.pop(),T=new Set(S).add(x);if(x===p[i]){ws.push(T);continue;}for(const [u,v] of supportArcs)if(u===x)pp.push([v,T]);}
 if(ws.length!==4||ws.some(w=>!w.has(X[i])||!w.has(Y[(i+k-1)%k])))throw new Error("mandatory");
 const direct=ws.find(w=>!w.has(Y[i])&&!w.has(X[(i+k-1)%k]));if(!direct||direct.size!==6)throw new Error("bypass");
 }
 for(let i=0;i<k;i++){
   const j=(i+1)%k;for(let h=0;h<k;h++)if(h!==i){ const coll=[...V[i]].filter(v=>V[h].has(v));const expect=h===j?[X[i],Y[i]]:(i===((h+1)%k)?[X[h],Y[h]]:[]);if(String(coll)!==String(expect))throw new Error("H mismatch");}
   const lev=v=>(i%2?-1:1)*(D[i][v]-D[j][v]);if(lev(X[i])-lev(Y[i])!==2)throw new Error("not strict");
 }
 return {k,n,m:a.length};
}
for(const k of [4,6,8,12,20,36])console.log(JSON.stringify(audit(k)));
