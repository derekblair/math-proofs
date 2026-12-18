default(parisizemax, 1000000000);
A = [[6,1225], [36,1225], [98,225]];
{
for(i=1,#A,
  q=A[i][1]; r=A[i][2];
  P=x^3-q*r^2;
  if(!polisirreducible(P), error("polynomial unexpectedly reducible"));
  T=thueinit(P,1);
  forstep(s=-1,1,2,
    W=thue(T,s*r^2);
    print("THUE\t",q,"\t",r,"\t",s,"\t",W)
  )
);
print("CERTIFIED-THUE-END");
}
quit;
