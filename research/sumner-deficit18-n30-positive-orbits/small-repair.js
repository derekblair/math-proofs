const cap=new Map([[14,26],[15,28],[16,31]]);
function Q(Q,m,k){return Math.floor((Q*m-Q*(Q-1)/2)/(m-k));}
function guard(m,t,U,K){const E=m-U;return E>=0 && K<=Math.max(E,2*(E+1-t));}
const directives=[];
for(let q=50;q<=57;q++)if(q*25>=q*(q-1)/2)directives.push([14,13,q,25,1,24,16]);
for(let q=52;q<=57;q++)for(let m=26;m<=27;m++)if(2*m>=q-1){
 directives.push([15,14,q,m,4,21,q===52?13:16]);
 directives.push([15,14,q,m,5,19,16]);
}
for(let q=54;q<=57;q++)if(2*27>=q-1)directives.push([15,15,q,27,1,26,16]);
for(let q=54;q<=57;q++)for(let m=27;m<=30;m++)if(2*m>=q-1){
 if(m===27)directives.push([16,15,q,m,3,24,16]);
 for(const [t,U,a] of [[4,20,16],[5,19,16],[6,19,q===54?14:16],[7,18,q===54?14:16],[8,16,16]])
  directives.push([16,15,q,m,t,U,a]);
}
for(let q=56;q<=57;q++)for(let m=28;m<=30;m++)if(2*m>=q-1)directives.push([16,16,q,m,4,22,16]);
for(const [b,e,q,m,t,u,a] of directives)if(!guard(m,t,u,Q(q,m,a)))throw Error(JSON.stringify([b,e,q,m,t,u,a,Q(q,m,a)]));
console.log("smaller guarded scenarios",directives.length);
