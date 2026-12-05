from pathlib import Path
import sys
parent=Path(sys.argv[1] if len(sys.argv)>1 else '..')
c=(parent/'dipole-cosets-normal-part.cpp').read_text()
a=(parent/'dipole-affine-action.cpp').read_text()
for side,s in [('coset',c),('affine',a)]:
    n='2*Q*Q' if side=='coset' else '2*Q'
    s=s.replace('using I=int64_t;',f'''#ifndef QUOTIENT
#define QUOTIENT 3
#endif
constexpr int Q=QUOTIENT, D={n};
using I=int64_t;''')
    s=s.replace('using Form=array<I,18>;','using Form=array<I,2*Q*Q>;')
    s=s.replace('using Row=array<I,18>;','using Row=array<I,D>;').replace('using Rows=array<Row,18>;','using Rows=array<Row,D>;').replace('using Row=array<I,6>;','using Row=array<I,D>;').replace('using Rows=array<Row,6>;','using Rows=array<Row,D>;')
    for var in 'ijk':
        s=s.replace(f'{var}<18;++{var}',f'{var}<D;++{var}').replace(f'{var}<6;++{var}',f'{var}<D;++{var}')
    s=s.replace('x.vertex*3+x.exp','x.vertex*Q+x.exp').replace('?3:1','?Q:1').replace('edgeRank=2;rank=6;all=9;','edgeRank=2;rank=D;all=Q*Q;')
    s=s.replace('qExp[j]=x%3;x/=3;','qExp[j]=x%Q;x/=Q;').replace('qExp[a.q]+3)%3','qExp[a.q]+Q)%Q')
    if side=='coset':
        s=s.replace('for(int k=0;k<3;++k)\n      t.form[6*k+3*a.q+(k+3-exponent)%3]', 'for(int k=0;k<Q;++k)\n      t.form[2*Q*k+Q*a.q+(k+Q-exponent)%Q]')
        s=s.replace('for(int k=0;k<3;++k)for(int i=0;i<2;++i){int t=6*k+3*j+i;','for(int k=0;k<Q;++k)for(int i=0;i<Q-1;++i){int t=2*Q*k+Q*j+i;')
    else:
        s=s.replace('for(int c=0;c<3;++c){','for(int c=0;c<Q;++c){').replace('x.form[6*c+k]-y.form[6*c+k]','x.form[D*c+k]-y.form[D*c+k]')
        s=s.replace('for(int k=0;k<3;++k) {\n      int from=(k+3-e)%3;','for(int k=0;k<Q;++k) {\n      int from=(k+Q-e)%Q;')
        s=s.replace('6*from,6,','D*from,D,').replace('3*a.q+(a.sign','Q*a.q+(a.sign').replace('t.form.begin()+6*k','t.form.begin()+D*k')
        s=s.replace('initial[3*j][3*j]=initial[3*j+1][3*j+1]=1;break;','for(int i=0;i<Q-1;++i){int t=Q*j+i;initial[t][t]=1;}break;')
    Path(f'{side}-prime.cpp').write_text(s)
