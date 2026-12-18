from pathlib import Path
from subprocess import check_output
from sys import executable

here=Path(__file__).resolve().parent
def out(path):
    return check_output([executable,'-I','-B',str(here/path)],text=True,cwd=here).splitlines()
a=out('scout.py')
b=out('targeted-scout.py')
assert len(a)==1 and len(b)==4 and a[0]==b[3]
assert b[0].startswith('J ')
assert b[1].startswith('packet False ')
assert b[2].startswith('packet True ')
print('FULL-SCOUT',a[0])
print('TARGET-J',b[0][2:])
print('TARGET-PACKET normal',b[1][13:])
print('TARGET-PACKET S3-rr0',b[2][12:])
print('NO-FULL-ROW')
