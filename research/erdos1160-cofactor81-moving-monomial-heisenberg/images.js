"use strict";
const I=[1,0,0,0,1,0,0,0,1],key=a=>a.join('');
const mul=(a,b)=>Array.from({length:9},(_,k)=>{let i=Math.floor(k/3),j=k%3;return(a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j])%3;});
const pow=(x,n)=>{let a=I;while(n-- >0)a=mul(a,x);return a;};
const ord=g=>{let a=I;for(let n=1;n<=96;n++){a=mul(a,g);if(key(a)===key(I))return n;}throw Error('order');};
const gl2=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
 const t=(a*d-b*c+9)%3;if(t)gl2.push([a,b,c,d,t]);
}
const perms=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[1,0,2],[2,1,0]];
const permS=p=>{let x=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(p[i]>p[j])x++;return x%2;};
const mon=(family)=>{let q=[];for(let p of (family.includes("C3")?perms.slice(0,3):perms))for(let k=0;k<8;k++){
 const par=(k+(k>>1)+(k>>2))%2;if(family.startsWith("E4")&&par!==(family.endsWith("sign")?permS(p):0))continue;
 const x=new Array(9).fill(0);for(let i=0;i<3;i++)x[3*i+p[i]]=1+((k>>i)&1);
 q.push(x);
}return q;};
const blk=(sl,mode)=>{let q=[];for(let [a,b,c,d,t] of gl2){if(sl&&t!==1)continue;for(let f of (mode==="full"?[1,2]:[mode==="det"?t:1]))q.push([a,b,0,c,d,0,0,0,f]);}return q;};
const groups={};for(let n of ["E4-C3","E4-S3","E4-S3-sign","D-C3","D-S3"])groups[n]=mon(n);
for(let [sl,mode] of [[true,"full"],[true,"1"],[false,"full"],[false,"1"],[false,"det"]])groups[(sl?"SL-":"GL-")+mode]=blk(sl,mode);
const row={};
for(let [name,G] of Object.entries(groups)){
 const S=new Set(G.map(key));if(S.size!==G.length)throw Error('dup');
 if(G.some(x=>G.some(y=>!S.has(key(mul(x,y))))))throw Error('closure');
 let pair=null;
 for(let x of G)for(let y of G)if(!pair){let A=[I],B=new Set([key(I)]);for(let i=0;i<A.length;i++)for(let z of [x,y]){
 const zz=mul(A[i],z), k=key(zz);if(!B.has(k)){B.add(k);A.push(zz);}
 }if(A.length===G.length)pair=[key(x),key(y)];}
 if((name.startsWith('E4')||name.startsWith('D-')||name==='SL-1'||name==='GL-1')&&!pair)throw Error('two generators '+name);
 const U=G.filter(x=>ord(x)===3),p=U[0],p2=mul(p,p);
 const norm=G.filter(x=>key(mul(x,p))===key(mul(p,x))||key(mul(x,p))===key(mul(p2,x))).length;
 if(norm===G.length || norm*U.length!==2*G.length)throw Error('Sylow-normalizer');
 const V=G.filter(x=>U.every(u=>key(mul(x,u))===key(mul(u,x)))) // contextual centralizer of all order3, not O2
 const expected={"E4-C3":[12,3],"E4-S3":[24,6],"E4-S3-sign":[24,6],"D-C3":[24,6],"D-S3":[48,12],"SL-full":[48,12],"SL-1":[24,6],"GL-full":[96,24],"GL-1":[48,12],"GL-det":[48,12]}[name];
 if(JSON.stringify([G.length,norm])!==JSON.stringify(expected))throw Error('expected '+name);
 const point=x=>{const f=x.find(p=>p);return x.map(a=>(f*a)%3).join('');};
 const pts=new Set();for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if(a||b||c)pts.add(point([a,b,c]));
 const orbs=[];
 while(pts.size){const z=Array.from(pts)[0].split('').map(Number);
 const O=new Set(G.map(x=>point(z.map((_,i)=>(x[i]*z[0]+x[3+i]*z[1]+x[6+i]*z[2])%3))));
 for(let z of O)if(!pts.delete(z))throw Error('projective orbit');
 orbs.push(O.size);
 }
 orbs.sort((a,b)=>a-b);if(JSON.stringify(orbs)!==(name.startsWith('E4')||name.startsWith('D-')?'[3,4,6]':'[1,4,8]'))throw Error('orbit sizes '+name);
 row[name]=[G.length,norm,U.length,V.length,orbs,pair];
}
console.log(JSON.stringify(row));
console.log("81 ten exceptional E27 linear images: exact closure and order-three normalizers PASS");
