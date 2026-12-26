from pathlib import Path
from subprocess import check_output
from sys import executable
root=Path(__file__).resolve().parent
def run(p):
    return check_output([executable,'-I','-B',str(root/p)],cwd=root,text=True).splitlines()
def normalize(s3,normal):
    result=s3[-1].split()
    assert result[:3]==['36','3434','3371'] and len(result)==7
    n=normal[-1].split()
    assert n[:3]==result[:3] and len(n)==6 and n[4]=='0'
    packets=['NORMAL-PACKET '+l[len('normal '):] for l in normal[:-1] if l.startswith('normal ')]
    return ('S3-ONLY '+' '.join(result),*packets,'NORMAL-ONLY '+' '.join(n[:4]),'NO-FULL-ROW')
if __name__=='__main__':
    print(*normalize(run('s3-control.py'),run('normal-diagnostic.py')),sep='\n')
