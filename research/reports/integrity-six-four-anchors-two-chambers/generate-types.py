from pathlib import Path
from types4 import cat, forms
for i in (9,10):
    shape=forms(4)[i]
    types=sum(cat(shape),[])
    path=Path(f"input-{i}.txt")
    print("shape",i,shape,"types",len(types))
    with path.open("w") as f:
        print(len(types),file=f)
        for p in types:
            print(len(p),*p,file=f)
