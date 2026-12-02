"use strict";
const N=[0,1,2,3,4];
const EA=[[0,1],[0,2],[0,3],[1,2],[1,3],[0,4],[4,5],[2,5],[3,6],[5,6]];
let E,H,F,u,seed=182801;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
function inst(edges,roles){
 E=edges;H=N.map(()=>N.map(()=>false));for(const a of N)for(let b=0;b<a;b++)H[a][b]=H[b][a]=(rnd()>>>29)>0;
 F=E.map(()=>N.map(a=>N.map(b=>H[a][b]?Number((rnd()>>>23)%7)-3:0)));
 u=Array.from({length:roles},()=>N.map(()=>Number((rnd()>>>21)%5)-2));
}
function literal(ok){
 let A=[],ans=0;function rec(i,p){
  if(p===0)return;if(i===u.length){if(ok(A))ans+=p;return;}
  for(const a of N){A.push(a);let w=u[i][a];for(let j=0;j<E.length;j++){let [x,y]=E[j];if(Math.max(x,y)===i)w*=F[j][A[x]][A[y]];}rec(i+1,p*w);A.pop();}
 }rec(0,1);return ans;
}
function W(i,j,a,b){let k=E.findIndex(([x,y])=>x===i&&y===j);if(k>=0)return F[k][a][b];k=E.findIndex(([x,y])=>x===j&&y===i);if(k<0)throw Error('edge');return F[k][b][a];}
function path(seq,p,x,at=1){
 if(at===seq.length-1)return W(seq[at-1],seq[at],p,x);
 let ans=0;for(const a of N)ans+=W(seq[at-1],seq[at],p,a)*u[seq[at]][a]*path(seq,a,x,at+1);
 return ans;
}
function makeA(){
 const D=N.map(z=>N.map(x=>N.map(y=>u[2][x]*u[3][y]*W(0,2,z,x)*W(0,3,z,y)*N.reduce((p,v)=>p+u[1][v]*W(0,1,z,v)*W(1,2,v,x)*W(1,3,v,y),0))));
 const P=N.map(z=>N.map(a=>path([0,4,5],z,a)));
 return {D,P};
}
function cdeg(z,a){return N.filter(x=>H[z][x]&&H[x][a]).length;}
function flA(D,P,ok){
 let ans=0;for(const z of N)for(const a of N)for(const s of N)if(H[a][s]&&ok(z,a,s))for(const y of N){
  let L=0;for(const x of N)L+=D[z][x][y]*W(2,5,x,a);
  ans+=L*P[z][a]*u[5][a]*W(5,6,a,s)*u[6][s]*W(6,3,s,y)*u[0][z];
 }return ans;
}
function metaA(D,P,ok,cap){
 let lo=0,hi=0;
 for(const x of N)for(const y of N){
  let zs=N.filter(z=>H[z][x]&&H[z][y]), js=[];
  for(const a of N)for(const s of N)if(H[a][s]&&H[a][x]&&H[s][y])js.push([a,s]);
  if(js.length<=cap){for(const z of zs)for(const [a,s] of js)if(ok(z,a,s))
   lo+=D[z][x][y]*u[0][z]*W(2,5,x,a)*u[5][a]*W(5,6,a,s)*u[6][s]*W(6,3,s,y)*P[z][a];
  }else{
   for(const [a,s] of js){let v=0;for(const z of zs)if(ok(z,a,s))v+=D[z][x][y]*u[0][z]*P[z][a];
    hi+=v*W(2,5,x,a)*u[5][a]*W(5,6,a,s)*u[6][s]*W(6,3,s,y);}
  }
 }return [lo,hi];
}
function localA(D,P,cap){
 let arr=[0,0,0,0];
 for(const z of N)for(let mode=0;mode<4;mode++){
  let sl=N.filter(s=>Number(cdeg(z,s)>cap)===(mode>>1)), al=N.filter(a=>Number(cdeg(z,a)>cap)===(mode&1));
  if(mode===0){for(const a of al)for(const s of sl)if(H[a][s])for(const x of N)if(H[z][x]&&H[x][a])for(const y of N)if(H[z][y]&&H[y][s])
   arr[mode]+=u[0][z]*D[z][x][y]*P[z][a]*u[5][a]*u[6][s]*W(2,5,x,a)*W(5,6,a,s)*W(6,3,s,y);
  }else if(mode===2){
   for(const x of N)for(const s of sl){let M=0;for(const a of al)M+=P[z][a]*u[5][a]*W(2,5,x,a)*W(5,6,a,s);
    for(const y of N)arr[mode]+=M*u[0][z]*D[z][x][y]*u[6][s]*W(6,3,s,y);}
  }else if(mode===1){
   for(const y of N)for(const a of al){let M=0;for(const s of sl)M+=u[6][s]*W(5,6,a,s)*W(6,3,s,y);
    for(const x of N)arr[mode]+=M*u[0][z]*D[z][x][y]*P[z][a]*u[5][a]*W(2,5,x,a);}
  }else{
   for(const a of al)for(const s of sl)if(H[a][s])for(const y of N){let M=0;for(const x of N)M+=D[z][x][y]*W(2,5,x,a);
     arr[mode]+=u[0][z]*M*P[z][a]*u[5][a]*u[6][s]*W(5,6,a,s)*W(6,3,s,y);}
  }
 }return arr;
}
function tinyA(cut){
 let ans=0;
 for(const z of N)if(cut(z))for(const v of N)for(const x of N)for(const y of N)for(const p of N){
  const k=u[0][z]*u[1][v]*u[2][x]*u[3][y]*u[4][p]*W(0,1,z,v)*W(0,2,z,x)*W(0,3,z,y)*W(0,4,z,p)*W(1,2,v,x)*W(1,3,v,y);
  if(!k)continue;let s0=0;for(const a of N)for(const s of N)s0+=W(4,5,p,a)*W(2,5,x,a)*W(5,6,a,s)*W(6,3,s,y)*u[5][a]*u[6][s];ans+=k*s0;
 }return ans;
}
function pinA(cut,role){
 let ans=0;for(const q of N)if(cut(q))for(const z of N)for(const v of N)for(const x of N)for(const y of N){
  const common=u[0][z]*u[1][v]*u[2][x]*u[3][y]*W(0,1,z,v)*W(0,2,z,x)*W(0,3,z,y)*W(1,2,v,x)*W(1,3,v,y);
  if(!common)continue;
  if(role===5)ans+=common*u[5][q]*W(2,5,x,q)*path([0,4,5],z,q)*path([5,6,3],q,y);
  else{
   let h=0;for(const p of N)for(const a of N)h+=u[4][p]*u[5][a]*W(0,4,z,p)*W(4,5,p,a)*W(2,5,x,a)*W(5,6,a,q);
   ans+=common*h*u[6][q]*W(6,3,q,y);
  }
 }return ans;
}
const stats={aChecks:0,aNonzero:0,aLocal:[0,0,0,0],aMeta:[0,0],bChecks:0,bNonzero:0,bLong:0};
function check(x,y,kind){if(x!==y)throw Error(JSON.stringify({x,y,kind}));stats[kind+'Checks']++;stats[kind+'Nonzero']+=!!y;}
for(let i=0;i<32;i++){
 inst(EA,7);const {D,P}=makeA();
 for(let j=0;j<8;j++){
  const ok=(z,a,s)=>(z%2)===(j&1)&&(a%2)===((j>>1)&1)&&(s%2)===((j>>2)&1);
  const want=literal(L=>ok(L[0],L[5],L[6])),M=metaA(D,P,ok,i%12);
  check(flA(D,P,ok),want,'a');check(M[0]+M[1],want,'a');M.forEach((x,k)=>stats.aMeta[k]+=!!x);
 }
 const want=literal(()=>true);
 for(const cut of [0,2,4]){const vals=localA(D,P,cut);check(vals.reduce((a,b)=>a+b),want,'a');vals.forEach((x,k)=>stats.aLocal[k]+=!!x);}
 const eligible=x=>x%2===0;
 check(tinyA(eligible),literal(L=>eligible(L[0])),'a');
 for(const k of [5,6])check(pinA(eligible,k),literal(L=>eligible(L[k])),'a');
}
function patternB(L){
 const S=[0,...Array.from({length:L-1},(_,i)=>6+i),4];
 return [[[0,1],[0,2],[0,3],[1,2],[2,4],[4,3],[3,5],[5,1],...S.slice(0,-1).map((x,i)=>[x,S[i+1]])],S];
}
function wedgeB(S,eligible) {
 let sum=0;for(const z of N)if(eligible(z))for(const x of N)for(const y of N)for(const w of N){
  let c=0,d=0;
  for(const a of N)c+=W(2,4,y,a)*W(4,3,a,w)*u[4][a]*path(S,z,a);
  for(const s of N)d+=W(3,5,w,s)*W(5,1,s,x)*u[5][s];
  sum+=c*d*u[0][z]*u[1][x]*u[2][y]*u[3][w]*W(0,1,z,x)*W(0,2,z,y)*W(0,3,z,w)*W(1,2,x,y);
 }return sum;
}
function tinyB(S,eligible) {
 let sum=0;for(const z of N)if(eligible(z))for(const x of N)for(const y of N)for(const w of N)for(const p of N){
  const k=u[0][z]*u[1][x]*u[2][y]*u[3][w]*u[S[1]][p]*W(0,1,z,x)*W(0,2,z,y)*W(0,3,z,w)*W(1,2,x,y)*W(0,S[1],z,p);
  if(!k)continue;let c=0,d=0;
  for(const a of N)c+=W(2,4,y,a)*W(4,3,a,w)*u[4][a]*path(S.slice(1),p,a);
  for(const s of N)d+=W(3,5,w,s)*W(5,1,s,x)*u[5][s];
  sum+=k*c*d;
 }return sum;
}
for(const L of [2,3,4])for(let i=0;i<(L===2?32:12);i++){
 const [G,S]=patternB(L);inst(G,L+5);
 for(const eligible of [z=>z%2===0,z=>z%2===1]){
  const want=literal(A=>eligible(A[0]));
  check(wedgeB(S,eligible),want,'b');check(tinyB(S,eligible),want,'b');if(L>2)stats.bLong+=2;
 }
}
console.log(JSON.stringify(stats));
