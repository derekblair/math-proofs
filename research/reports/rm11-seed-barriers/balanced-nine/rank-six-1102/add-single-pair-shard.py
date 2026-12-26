from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a=" for(int i=from;i<int(Zloc.size());i++){\n  int x=Zloc[i];if(bad[x]&active)continue;"
b=""" for(int i=from;i<int(Zloc.size());i++){
  int x=Zloc[i];
  if(paired==1)if(const char* f=getenv("R6_PAIR_KEY"))if(x!=atoi(f))continue;
  if(bad[x]&active)continue;"""
assert s.count(a)==1
Path(sys.argv[2]).write_text(s.replace(a,b))
