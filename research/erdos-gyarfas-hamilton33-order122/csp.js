const printResult = v => console.log(JSON.stringify(v));

const p2=x=>x>=4&&(x&(x-1))===0, pairs=[[0,1],[0,2],[1,2]];
const allow=(i,j,d)=>{const m=i===0||j===0?3:5;for(let a=m;a<=14;a++)if(p2(d+a+2))return false;return true;};
function run(Smax){
 const Max=Smax-50, P=Array.from({length:12},(_,i)=>2**(i+2)).filter(x=>x<Max);
 const Qs=[];for(let a of P)for(let b of P)for(let c of P){
  let q=[a,b,c];if(1+Math.max(24,a)+1+Math.max(24,b)+1+Math.max(24,c)>Smax)continue;
  if(pairs.every(([i,j])=>allow(i,j,q[i]+q[j]-2)))Qs.push(q);
 }
 let tested=0,Lcount=0,Dcount=0, sol;
 for(let q of Qs)for(let r of Qs){
  if(JSON.stringify(q)>JSON.stringify(r))continue; // exchanging tips
  const lower=q.map((x,i)=>1+Math.max(24,x,r[i]));
  if(lower.reduce((a,b)=>a+b)>Smax)continue;
  let legs=[];
  for(let i=0;i<3;i++){
   let U=[],V=[],cap=Smax-lower[(i+1)%3]-lower[(i+2)%3];
   for(let z=2;z<=cap-3;z+=2){
    if(q.every((w,j)=>j===i||allow(i,j,z+w)))U.push(z);
    if(r.every((w,j)=>j===i||allow(i,j,z+w)))V.push(z);
   }
   let X=[];
   for(let x of U)for(let y of V)if(p2(x+y)&&x+y<cap)X.push({x,y,p:x+y,s:Math.max(lower[i],x+y+1,x+y===32?35:0)});
   legs.push(X);
  }
  const compatible=(i,j,A,B)=>allow(i,j,A.x+B.x+2)&&allow(i,j,A.y+B.y+2)&&!p2(A.p+B.p+4);
  const inside=(i,j,H,d)=>{const u=[q[i]-2,H[i].x],U=[r[i]-2,H[i].y],v=[q[j]-2,H[j].x],V=[r[j]-2,H[j].y];
    for(let x of u)for(let y of V)if(!allow(i,j,x+y+2+d))return false;
    for(let x of U)for(let y of v)if(!allow(i,j,x+y+2+d))return false;
    return true;};
  for(let A of legs[0])for(let B of legs[1]){
   if(A.s+B.s+lower[2]>Smax||!compatible(0,1,A,B))continue;
   for(let C of legs[2]){
    let H=[A,B,C], size=A.s+B.s+C.s;
    if(size>Smax||!compatible(0,2,A,C)||!compatible(1,2,B,C))continue;
    Lcount++;
    if(pairs.some(([i,j])=>!inside(i,j,H,H[3-i-j].p+2)))continue;
    let DD=[];
    for(let [i,j] of [[1,2],[0,2],[0,1]]){
     let k=3-i-j;
     DD.push(P.filter(d=>size-H[k].s+Math.max(H[k].s,d+1,d===4?H[k].p+3:0)<=Smax&&inside(i,j,H,d)&&
              !p2(d+H[i].p+2)&&!p2(d+H[j].p+2)));
    }
    for(let x of DD[0])for(let y of DD[1])for(let z of DD[2]){
      Dcount++;
      let d=[x,y,z];if(new Set(d).size!==3)continue;
      let s=H.map((A,i)=>Math.max(A.s,d[i]+1,d[i]===4?A.p+3:0));
      if(s.reduce((a,b)=>a+b)>Smax)continue;
      
      const es=H.map((A,i)=>[[q[i]-2,A.x],[r[i]-2,A.y],[d[i],A.p+2]]);
      function valid(){
       for(const [i,j] of pairs){
        const k=3-i-j;
        for(let t=0;t<2;t++){
         for(let x of es[i][t])for(let y of es[j][t])if(!allow(i,j,x+y+2))return false;
         for(let x of es[i][t])for(let y of es[j][1-t])for(let z of es[k][2])if(!allow(i,j,x+y+z+2))return false;
        }
        for(let a of es[i][2])for(let b of es[j][2])if(p2(a+b))return false;
       }
       return true;
      }
      const original=s.slice();
      for(let owner=-1;owner<3;owner++){
      if(d.includes(4)&&d[owner]!==4)continue;
      if(owner!==-1&&!es[owner][2].includes(4))es[owner][2].push(4);
      if(!valid()) {
       if(owner!==-1&&d[owner]!==4)es[owner][2].pop();
       continue;
      }
      const vars=[];
      for(let i=0;i<3;i++)for(let t=0;t<3;t++){
       let dom=[],cap=Smax-s[(i+1)%3]-s[(i+2)%3];
       for(let a=t===2?4:2;a+3<=cap;a+=2){
        es[i][t].push(a,a+2);if(valid())dom.push(a);es[i][t].pop();es[i][t].pop();
       }
       if(dom.length===0)break;
       vars.push({i,t,dom});
      }
      
      if(vars.length!==9){if(owner!==-1&&d[owner]!==4)es[owner][2].pop();continue;}
      for(let i=0;i<3;i++)if(i!==owner){
       const dom=[];
       for(let p of P){
        let v=p+2; if(v+1+original[(i+1)%3]+original[(i+2)%3]>Smax)continue;
        es[i][2].push(v);if(valid())dom.push(v);es[i][2].pop();
       }
       vars.push({i,t:3,dom});
      }
      
      if(owner!==-1){
       const i=owner;
       for(let side=0;side<2;side++){
        
        const rr=side===0?[q[i]-2,H[i].x]:[r[i]-2,H[i].y];
        for(let kind=0;kind<2;kind++){
         const z=rr[kind],dom=[{v:z+2,hit:false}];
         for(let k=1;k<z;k+=2)if(!p2(z-k+1) && (kind===0 || !p2(k+(side===0?H[i].y:H[i].x)+1)))
              dom.push({v:k+1,hit:true});
         vars.push({i,t:side===0?5:4,dom,source:z,kind});
        }
       }
      }
      vars.sort((a,b)=>a.dom.length-b.dom.length);
      
      let W=[[],[],[]], DDsol, transfers=[], throughHit=0;
      function coverDD(){
       const options=[];
       const Cmax=i=>Smax-s[(i+1)%3]-s[(i+2)%3];
       const caps=[0,1,2].map(Cmax);
       function testShape(mask,atoms){
        let need=s.slice();
        for(const [i,t,v] of atoms)need[i]=Math.max(need[i],v+(t===2?-1:1));
        if(need.reduce((a,b)=>a+b)>Smax)return;
        for(const [i,t,v] of atoms)es[i][t].push(v);
        const ok=valid();
        for(const [i,t] of atoms)es[i][t].pop();
        if(ok)options.push({mask,atoms});
       }
       for(const [i,j] of pairs){
        const k=3-i-j,m=i===0?3:5;
        for(const p of [4,8,16,32,64,128,256,512]){
         const d=p-1-m;
         for(let t=0;t<2;t++){
          let bm=(1<<(6+i))|(1<<(6+j))|(1<<(i+3*t));
          for(let x=2;x<caps[i];x+=2){
           let y=d-2-x;
           if(y>=2&&y<caps[j])testShape(bm|(1<<(j+3*t)),[[i,t,x],[j,t,y]]);
           for(let z=2;z<caps[j];z+=2){
            let w=d-2-x-z;
            if(w<4||w>caps[k]+1||w===4&&owner!==k)continue;
            testShape(bm|(1<<(j+3*(1-t)))|(1<<k)|(1<<(k+3)),[[i,t,x],[j,1-t,z],[k,2,w]]);
           }
          }
         }
        }
       }
       let byBit=Array.from({length:9},(_,i)=>options.filter(o=>o.mask&(1<<i)));
       let chosen=[];
       function dfs(mark){
        if(mark===511)return true;
        let b=-1;for(let i=0;i<9;i++)if(!(mark&(1<<i))&&(b<0||byBit[i].length<byBit[b].length))b=i;
        for(let o of byBit[b]){
         const old=s.slice();
         for(let [i,t,v] of o.atoms){s[i]=Math.max(s[i],v+(t===2?-1:1));es[i][t].push(v);}
         chosen.push(o);
         if(s.reduce((a,b)=>a+b)<=Smax&&valid()&&dfs(mark|o.mask))return true;
         chosen.pop();
         for(let [i,t] of o.atoms)es[i][t].pop();
         for(let i=0;i<3;i++)s[i]=old[i];
        }
        return false;
       }
       if(dfs(0)){DDsol=chosen;return true;}
       return false;
      }
      function fit(n){
       if(n===vars.length)return coverDD();
       let {i,t,dom,source,kind}=vars[n],old=s[i];
       for(let opt of dom){
        const v=t>=4?opt.v:opt, hit=t>=4&&kind===1&&opt.hit;
        if(hit&&throughHit)continue;
        s[i]=Math.max(old,v+(t>=3?1:3));
        if(s.reduce((a,b)=>a+b)>Smax)continue;
        const key=t>=4?t-4:Math.min(t,2);es[i][key].push(v);if(t<3)es[i][key].push(v+2);if(t>=4){transfers.push({sideFrom:1-(t-4),source,through:kind===1,hit:opt.hit,value:v});if(hit)throughHit++;}
        else W[i][t]=v;
        if(valid()&&fit(n+1))return true;
        es[i][key].pop();if(t<3)es[i][key].pop();if(t>=4){transfers.pop();if(hit)throughHit--;}
       }
       s[i]=old;return false;
      }
      if(fit(0))return {Smax,sol:{q,r,H,d,s,window:W,owner,DDsol,transfers},Lcount,Dcount,patterns:Qs.length};
      if(owner!==-1&&d[owner]!==4)es[owner][2].pop();
      }
    }
   }
  }
 }
 return {Smax,sol:null,Lcount,Dcount,patterns:Qs.length};
}
for(let S of [103,105]){const R=run(S);if((S===105)!==!!R.sol)throw R;printResult(R);}