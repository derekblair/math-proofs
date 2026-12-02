def reason(S,j):
 L=S[-1];g={L-v for v in S}
 if j==2 and sum(v>0 and v%2==0 for v in g)==3:return 'A2'
 if j==5 and L==67 and g in ({0,2,3,4,6},{0,2,3,4,8}):return 'A5'
 return None
