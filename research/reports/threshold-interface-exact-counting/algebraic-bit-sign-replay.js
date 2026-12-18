/* Independent exact comparison replay, Node >=18. */
const abs=x=>x<0n?-x:x, sgn=x=>x<0n?-1:x>0n?1:0, bits=x=>abs(x).toString(2).length;
const pow=(x,n)=>x**BigInt(n);
function root(n,d){let a=1n<<BigInt(Math.ceil(bits(n)/d));const D=BigInt(d);
 for(;;){const b=((D-1n)*a+n/pow(a,d-1))/D;if(b>=a)return a;a=b;}}
function sign(terms,d,A,s,e,B,t){
 const dx=Math.max(...terms.map(q=>q[1])),dy=Math.max(...terms.map(q=>q[2]));
 const T=pow(s,d*dx)*pow(t,e*dy),S=1n+terms.reduce((z,[c])=>z+abs(c),0n);
 const R=1n+(A>B?A:B),H=S*pow(R,dx+dy)*T;
 const reciprocal=1n<<BigInt(bits(H)*(d*e-1)+bits(T));
 const G=S*BigInt(dx+dy+1)*pow(R,dx+dy);
 const Q=1n<<BigInt(bits(8n*G*reciprocal));
 const x=root(A*pow(Q,d),d)/s,y=root(B*pow(Q,e),e)/t;
 const p=terms.reduce((z,[c,i,j])=>z+c*pow(x,i)*pow(y,j)*pow(Q,dx+dy-i-j),0n);
 return 2n*abs(p)*reciprocal<pow(Q,dx+dy)?0:sgn(p);
}
let n=0,zeros=0;
function check(terms,d,A,s,e,B,t,v){if(sign(terms,d,A,s,e,B,t)!==v)throw Error("sign "+n);n++;zeros+=+(v===0);}
for(let k=1;k<=120;k++){
 const Q=(1n<<BigInt(3*k))+BigInt(k),a=2n,s=3n,b=3n,t=5n;
 const x=root(a*pow(Q,3),3)/s,y=root(b*pow(Q,4),4)/t;
 for(const f of [1n,-1n])for(const u of [-1n,0n,1n]){
  check([[f*(x+u),0,0],[-f*Q,1,0]],3,a,s,4,b,t,sgn(f*(pow(s*(x+u),3)-a*pow(Q,3))));
  check([[f*(y+u),0,0],[-f*Q,0,1]],3,a,s,4,b,t,sgn(f*(pow(t*(y+u),4)-b*pow(Q,4))));
 }
 check([[27n,3,0],[625n,0,4],[-5n,0,0]],3,a,s,4,b,t,0);
 const dependent=[[9n,2,0],[-5n,0,1]];
 check(dependent,3,2n,3n,3,4n,5n,0);
 check([...dependent,[Q,1,1]],3,2n,3n,3,4n,5n,1);
}
console.log(JSON.stringify({checked:n,near:1440,exactTies:zeros}));