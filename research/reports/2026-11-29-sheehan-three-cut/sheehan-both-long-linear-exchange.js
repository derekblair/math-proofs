function replay(){
for(let m=6;m<=256;m+=2){
 const X=i=>(i+m)%m,Y=i=>m+(i+m)%m,e=(x,y)=>2*m*Math.min(x,y)+Math.max(x,y);
 const set=(l,h)=>new Set(Array.from({length:m},(_,i)=>[e(X(i),Y(i+l)),e(X(i),Y(i+h))]).flat()),R=set(2,3),B=set(0,1),a=Y(3),b=X(0),c=X(1);
 const ck=(q,msg)=>{if(!q)throw Error(m+': '+msg);};
 B.delete(e(X(0),Y(0)));B.delete(e(X(1),Y(1)));B.add(e(b,c));B.add(e(Y(0),Y(1)));
 function cycle(S){const z=Array.from({length:2*m},()=>[]);for(const d of S){let u=d/(2*m)|0,v=d%(2*m);z[u].push(v);z[v].push(u);}ck(z.every(P=>P.length===2),'degree');let P=[],u=b,p=-1;do{P.push(u);let v=z[u].find(v=>v!==p);p=u;u=v;}while(u!==b);ck(P.length===2*m,'connectedness');return P;}
 cycle(R);let P=cycle(B);ck(![...B].some(d=>R.has(d)),'color overlap');
 if(P[1]===c)P=[b,...P.slice(1).reverse()];
 ck(P.at(-1)===c&&P.indexOf(a)>2&&P.indexOf(a)<P.length-3,'blue split');
 let H=new Set(R),i=m-1;
 for(let j=0;j<m/2;j++){let r=j===0?3:2,s=j===m/2-1?1:0,t=(i+r-s)%m,d=e(X(t),Y(i+r));ck(H.delete(e(X(i),Y(i+r)))&&B.has(d)&&!H.has(d),'exchange');H.add(d);i=t;}
 cycle(H);ck(i===m-1&&[e(a,b),e(a,c),e(X(2),Y(5))].every(d=>H.has(d)),'marks');
 ck([...H].filter(d=>!R.has(d)).length===m/2,'distance');
}
return 'Verified m=6,8,...,256 (126 sheet orders).';
}
console.log(replay());
