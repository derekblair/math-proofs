import ast
from pathlib import Path
from subprocess import check_output
from sys import executable
root=Path(__file__).resolve().parent
def run(p):
    return check_output([executable,'-I','-B',str(root/p)],cwd=root,text=True).splitlines()
def normalize(support,target,full):
    assert len(support)==5 and len(target)==2 and len(full)==1
    t=target[0].split()
    assert t[:2]==['row','15'] and len(t)==4
    assert target[1].split()==['36','3434','3371',t[3],'0',t[3]]
    assert full[0].split()[:3]==['36','3434','3371']
    return ('SUPPORT-DIVISOR-COUNTS '+' '.join(str(len(ast.literal_eval(row[row.rfind(' [')+1:]))) for row in support),
            'TARGET-NORMAL-S15 36 '+' '.join(t[2:]), 'FULL-SCOPED-SCOUT '+full[0], 'NO-FULL-ROW')
if __name__=='__main__':
    print(*normalize(run('support-divisors.py'),run('targeted-scout.py'),run('scout.py')),sep='\n')
