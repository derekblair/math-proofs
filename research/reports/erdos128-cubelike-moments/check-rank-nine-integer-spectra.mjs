import assert from "node:assert/strict";
const N=512n, H=41n, mod=(a,b)=>((a%b)+b)%b;
const floor=(a,b)=>(a-mod(a,b))/b,ceil=(a,b)=>-floor(-a,b);
const C=(L,a,x)=>(x-L)*(x-a)*(x-a-4n);
const ccoeff=(L,a)=>[-L*a*(a+4n),L*(2n*a+4n)+a*(a+4n),-(L+2n*a+4n),1n];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
function sqFloor(k,t){
    if(!k){assert(t===0n);return 0n;}
    const z=2n*(t/(2n*k));
    return k*z*z+(t-k*z)*(2n*z+2n);
}
function profiles(m) {
    const out=[];
    for(const f of [0n,1n])for(let c=f?0n:2n;c<=(f?0n:m);c+=2n){
        let lo=f*(3n*m-2n), hi=m*m;
        for(const s of [1n,-1n]){
            const p=+(s===1n), b=BigInt(p),z=m-(1n-s),L=2n*H-m+mod(z-(2n*H-m),4n);
            const M=[N/2n-b,s*N*f/2n-b*m,N*(m+s*c)/2n-b*m*m,-b*m**3n];
            for (let a=L;a<=m;a+=4n){
                const v=dot(ccoeff(L,a),M);
                if(s===1n) lo=lo>ceil(-2n*v,N)?lo:ceil(-2n*v,N);
                else hi=hi<floor(2n*v,N)?hi:floor(2n*v,N);
            }
        }
        lo+=mod(f*(3n*m-2n)-lo,6n);
        for(let d=lo;d<=hi;d+=6n)out.push([f,c,d]);
    }
    return out;
}
function coeff(roots){
    let p=[1n];
    for(const x of roots){
        const q=Array(p.length+1).fill(0n);
        p.forEach((v,i)=>{q[i]-=x*v;q[i+1]+=v;});
        p=q;
    }
    return p;
}
let visited=0, subtrees=0, ranks=0;
function solve(m,cls,c,d){
    const principal=cls===-1n?0n:1n;
    const m0=cls===0n?N:N/2n;
    const z=m-(cls===-1n?2n:0n);
    const L=2n*H-m+mod(z-(2n*H-m),4n);
    const M=cls===0n?[N-1n,-m,N*m-m*m,-(m**3n)]:
        [m0-principal,-principal*m,N*(m+cls*c)/2n-principal*m*m,cls*N*d/2n-principal*m**3n];
    let lower;
    if(cls===0n)lower=N*(m*m+sqFloor(N-m-1n,m*(m-1n)))-m**4n;
    else if(cls===1n)lower=N/2n*((m+c)**2n+sqFloor(m-c,d)+sqFloor(N/2n-1n-m+c/2n,m*m-m-c-d))-m**4n;
    else lower=N/2n*((m-c)**2n+sqFloor(m-c,d));
    const all=[];for(let x=L;x<=m;x+=4n)all.push(x);
    const caps=all.map(a=>dot(ccoeff(L,a),M));
    if(caps.some(v=>v<0n))return null;
    const data=[];
    for(const x of all){
        let u=M[0];const charges=all.map(a=>C(L,a,x));
        for(let i=0;i<charges.length;i++)if(charges[i]>0n&&caps[i]/charges[i]<u)u=caps[i]/charges[i];
        if(u>0n)data.push({x,u,charges,powers:[1n,x,x*x,x**3n,x**4n]});
    }
    if(!data.length)return null;
    const xmin=data[0].x,xmax=data.at(-1).x;
    for(let i=0;i+1<data.length;i++){
        const h=coeff([xmin,xmax,data[i].x,data[i+1].x]);
        if(-dot(h.slice(0,4),M)<lower)return null;
    }
    const order=[...data].sort((a,b)=>Number(b.u-a.u));
    const piv=order.slice(0,4), rest=order.slice(4).reverse(), rhs=M.slice(), budget=caps.slice(), weights=[];
    const bases=piv.map((v,i)=>{
        const others=piv.filter((_,j)=>j!==i).map(y=>y.x);
        return [coeff(others),others.reduce((D,z)=>D*(v.x-z),1n)];
    });
    function loop(k,W4){
        subtrees++;
        if(k===rest.length){
            const mult=piv.map((v,i)=>{
                const [poly,den]=bases[i],num=dot(poly,rhs.slice(0,poly.length));
                return num%den===0n?num/den:-1n;
            });
            visited++;
            if(mult.some((t,i)=>t<0n||t>piv[i].u))return null;
            for(let p=0;p<4;p++)if(piv.reduce((s,v,i)=>s+mult[i]*v.powers[p],0n)!==rhs[p])return null;
            if(W4+piv.reduce((s,v,i)=>s+mult[i]*v.powers[4],0n)<lower)return null;
            if (cls===0n) {
              const parity=x=>mod((m-x)/4n,2n)===0n?1n:-1n;
              const W=1n+piv.reduce((s,v,i)=>s+mult[i]*parity(v.x),0n)+rest.reduce((s,v,i)=>s+weights[i]*parity(v.x),0n);
              if(![0n,32n,64n,128n,256n,512n].includes(W<0n?-W:W))return null;
            }
            return [...piv.map((obj,i)=>[Number(obj.x),Number(mult[i])]),...rest.map((obj,i)=>[Number(obj.x),Number(weights[i])])];
        }
        const v=rest[k];let u=v.u<rhs[0]?v.u:rhs[0];
        for(let i=0;i<budget.length;i++)if(v.charges[i]>0n&&budget[i]/v.charges[i]<u)u=budget[i]/v.charges[i];
        for(let t=0n;t<=u;t++){
            for(let p=0;p<4;p++)rhs[p]-=t*v.powers[p];
            for(let i=0;i<budget.length;i++)budget[i]-=t*v.charges[i];
            weights[k]=t;
            const q=loop(k+1,W4+t*v.powers[4]);
            for(let p=0;p<4;p++)rhs[p]+=t*v.powers[p];
            for(let i=0;i<budget.length;i++)budget[i]+=t*v.charges[i];
            if(q)return q;
        }
        return null;
    }
    ranks++;
    return loop(0,0n);
}
const remain=[];
const inventory=[];
for(const m of [127n,129n])for(const [f,c,d] of profiles(m)){
    if(f!==0n)throw Error("unexpected membership");
    if(d>(m-c)*(m-c-1n))continue;
    const plus=solve(m,1n,c,d);
    if(plus){inventory.push([Number(m),Number(c),Number(d)]);const minus=solve(m,-1n,c,d);if(minus)remain.push({m:Number(m),c:Number(c),d:Number(d),plus,minus});}
}
const zero=solve(129n,0n,0n,0n);
assert(remain.length===0);assert(zero===null);
console.log({ranks,visited,subtrees,plusSurvived:inventory.length,remain,zero});
