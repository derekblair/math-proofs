const n=23000n;let count=0;
const F=(a,b=1n)=>[a,b],A=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],M=(x,y)=>[x[0]*y[0],x[1]*y[1]],S=(x,y)=>A(x,[-y[0],y[1]]),D=(x,y)=>M(x,[y[1],y[0]]),P=(x,k)=>[x[0]**k,x[1]**k];
function g(x,y,l){if(x[0]*y[1]<=y[0]*x[1])throw Error(l);count++;}
const z=F(1n,n),e=F(1059n,10000n),ed=F(1159n,10000n),f=F(34763n,1000n);
const B=(d)=>A(D(P(d,2n),F(2n)),A(D(M(d,z),F(2n)),P(z,2n)));
const R=(d,m)=>D(B(d),S(F(1n),D(M(F(2n),z),m)));
const cube=(s,L)=>g(M(P(s,4n),F(n)),P(M(F(2n),L),3n),"cubic");
g(f,M(F(2n),M(F(131n,31n),M(F(37n,18n),F(2001n,1000n)))),"factor");
g(F(15166n,100n),F(15165n,100n),"sqrt bounds");
g(P(F(15166n,100n),2n),F(n),"sqrt upper");
g(F(n),P(F(15165n,100n),2n),"sqrt lower");
g(M(F(24n),F(28n,10n)),D(F(171n),F(28n,10n)),"first plane bonus");
g(S(F(1n),D(M(f,A(M(F(28n,10n),F(15166n,100n)),F(1n))),F(n))),F(356n,1000n),"first macro");
for(const [a,k,anext] of [[F(89n,1000n),170n,F(185n,1000n)],[F(185n,1000n),100n,F(212n,1000n)],[F(212n,1000n),70n,F(0n)]]){
const loss=A(F(2n,k),D(z,S(a,z)));
g(A(M(F(19n),S(F(1n),M(F(3n),loss))),M(F(8n),a)),F(19n),"seeded all-three");
g(M(F(19n),S(F(1n),M(F(3n),A(loss,F(4n,100n))))),F(15n),"seeded <=2");
g(S(F(1n),A(loss,F(3n,19n))),F(81n,100n),"pure three");
if(anext[0]>0n)g(S(F(1n),D(M(f,F(k)),F(n))),M(F(4n),anext),"next macro");
}
g(F(2435n),M(f,F(70n)),"final exterior");
g(F(615n,1000n),M(F(401n,100n),A(D(P(F(55295n,100000n),2n),F(2n)),A(z,P(z,2n)))),"noncop cap");
g(F(23n),A(M(F(615n,1000n),A(D(F(1n),F(2905n,100000n)),D(F(1n),F(447n,1000n)))),A(e,z)),"noncop R");
g(F(155n,1000n),D(F(46n),M(F(n),M(F(291n,10000n),F(44705n,100000n)))),"reverse");
g(S(F(7882n,10000n),F(1583n,n)),F(71n,100n),"partial");
g(F(71n,100n),A(M(F(6n),e),F(7n,n)),"partial cap");
g(F(563n,100000n),R(e,F(2905n,100000n)),"q2 r");
g(F(195n,1000n),D(F(563n,100000n),F(2905n,100000n)),"q2 M");
cube(F(593n,1000n),F(7n));
g(F(566n,100000n),R(e,F(991n,100000n)),"q3 r");
g(F(572n,1000n),D(F(566n,100000n),F(991n,100000n)),"q3 M");
g(F(2162n,10000n),M(F(2n),e),"q3 min freq");
g(F(2945n,1000n),A(M(F(3n),F(572n,1000n)),M(F(11n,2n),e)),"q3 final");
g(F(6751n,1000000n),R(ed,F(1905n,100000n)),"tiny r");
g(F(355n,1000n),D(F(6751n,1000000n),F(1905n,100000n)),"tiny small M");
g(F(16n,1000n),D(F(6751n,1000000n),F(442n,1000n)),"tiny large M");
cube(F(752n,1000n),F(9n));
g(F(213n,1000n),D(M(F(105n,1000n),B(e)),M(S(F(1n),F(4n,68n)),F(68n,n))),"q4 M");
console.log({count});