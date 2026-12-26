# [HP] write circulant colouring files: red graph and blue (complement) graph
import sys
def circ(n,D):
    D=set(D)|{n-d for d in D}
    return [[1 if i!=j and ((j-i)%n) in D else 0 for j in range(n)] for i in range(n)]
def write(M,path):
    with open(path,'w') as f:
        f.write(f"{len(M)}\n"+'\n'.join(''.join(map(str,r)) for r in M)+'\n')
def comp(M): n=len(M); return [[0 if i==j else 1-M[i][j] for j in range(n)] for i in range(n)]
K={'5_11':(182,[4,5,7,13,21,22,29,30,31,36,39,40,43,48,50,54,61,63,64,65,66,68,70,74,75,77,80,81,82,83,84,87,88,91]),
   '6_9':(182,[3,4,6,7,10,12,15,17,20,25,26,28,29,32,38,39,40,41,42,43,45,46,51,52,53,55,56,59,60,65,66,69,71,73,79,84,85]),
   '6_10':(203,[3,5,6,7,9,10,11,12,14,17,19,20,21,22,24,25,26,28,34,36,38,41,42,43,45,51,53,55,59,75,79,81,83,89,91,92,93,96,97,98,100]),
   '5_12':(202,[1,2,7,9,10,15,16,19,22,23,27,28,33,35,36,41,45,48,49,51,52,59,60,62,66,71,73,76,78,79,85,86,88,91,92,97,99,101])}
if __name__=='__main__':
    for k,(n,D) in K.items():
        M=circ(n,D); write(M,f'/workspace/research/HIGHPROFILE/ramsey/data/kuz_{k}_red.txt'); write(comp(M),f'/workspace/research/HIGHPROFILE/ramsey/data/kuz_{k}_blue.txt')
