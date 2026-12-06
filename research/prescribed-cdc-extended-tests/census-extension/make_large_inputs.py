"""Normalize three public HoG adjacency lists and one static graph6 bank."""
import json
for g in (57244,57278,1427):
 M=json.load(open(f'HoG-{g}.json'))['adjacencyMatrix']
 n=len(M)
 E=[(i,j)for i in range(n)for j in range(i+1,n)if M[i][j]]
 assert len(E)==3*n//2 and all(sum(M[i])==3 and not M[i][i]for i in range(n))
 assert all(M[i][j]==M[j][i]for i in range(n)for j in range(n))
 print(n,len(E))
 for i,j in E:print(i,j)
for text in open('44-odd4.g6'):
 text=text.strip(); n=ord(text[0])-63; E=[]; k=0
 for j in range(n):
  for i in range(j):
   if (ord(text[1+k//6])-63)>>(5-k%6)&1:E.append((i,j))
   k+=1
 assert n==44 and len(E)==66
 print(n,len(E))
 for i,j in E:print(i,j)
