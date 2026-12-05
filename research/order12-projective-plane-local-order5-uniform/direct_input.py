from uniform import classes
deletions=[(0,1,2),(3,6,2),(1,2,3),(2,3,4),(10,0,2),(0,1,2)]
for (label,M),D in zip(classes(),deletions,strict=True):
    print(label,*D,*(x for m in M for e in m for x in e))
