from local import *
import explore
explore.A=P[1]  # center pentagon in the three-face sector checker
H6,H7,H8=[list(a for a in face_edge(P[1],0,1,0,1,high=d) if len(a)==d) for d in (6,7,8)]
for X,Y in (*product((H6,H7),repeat=2),(H6,H8),(H8,H6)):
 assert all(not explore.meeting(a,b,1,0,0) for a,b in product(X,Y))
print('P1 marked corner without adjacent P1: at least one >=8; if other is 6, at least one >=9')
