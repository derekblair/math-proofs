from pathlib import Path
s=Path('dipole-cert.cpp').read_text()
t=s.replace('array<int,10>','array<int,15>').replace('array<Rows,2>','array<Rows,3>').replace('array<unsigned,11>','array<unsigned,16>').replace('side<2','side<3')
t=t.replace('t.form[5+j]=mod(t.form[5+j]+a.sign*pow3[exponent]*coeff[1][a.q][j]);','t.form[5+j]=mod(t.form[5+j]+a.sign*pow3[exponent]*coeff[1][a.q][j]);\n      t.form[10+j]=mod(t.form[10+j]+a.sign*pow3[(2*exponent)%3]*coeff[2][a.q][j]);')
t=t.replace('initial[1][j][j]=1;break;', 'initial[1][j][j]=initial[2][j][j]=1;break;')
Path('triple-cert.cpp').write_text(t)
t=s.replace('int p,omega,pow3[3];','int p,pow3[3];\n  int A[25][25]{}, S[25][25]{}, M[25][25]{}, I[25]{};')
a=t.index('  int inv(int a)const');b=t.index('  void setCoeffs',a)
t=t[:a]+t[b:]
t=t.replace('mod(-rows[i][j])','S[0][rows[i][j]]').replace('inv(ax[i])','I[ax[i]]').replace('mod(ax[j]*v)','M[ax[j]][v]').replace('mod(rows[k][j]-m*ax[j])','S[rows[k][j]][M[m][ax[j]]]').replace('mod(x.form[5*side+k]-y.form[5*side+k])','S[x.form[5*side+k]][y.form[5*side+k]]')
a=t.index('Runner(int n,int prime)');b=t.index('    rank=2;all=9;',a)
t=t[:a]+'''Runner(int n,int prime):p(prime),size(n) {
    pow3[0]=1;pow3[1]=p;pow3[2]=p*p-1;
    for(int x=0;x<p*p;++x) for(int y=0;y<p*p;++y){
      int a=x%p,b=x/p,c=y%p,d=y/p;
      A[x][y]=mod(a+c)+p*mod(b+d);
      S[x][y]=mod(a-c)+p*mod(b-d);
      M[x][y]=mod(a*c-b*d)+p*mod(a*d+b*c-b*d);
      if(M[x][y]==1)I[x]=y;
    }
    for(int x=1;x<p*p;++x)assert(I[x]);
'''+t[b:]
t=t.replace('t.form[j]=mod(t.form[j]+a.sign*coeff[0][a.q][j]);','t.form[j]=(a.sign==1?A:S)[t.form[j]][coeff[0][a.q][j]];').replace('t.form[5+j]=mod(t.form[5+j]+a.sign*pow3[exponent]*coeff[1][a.q][j]);','t.form[5+j]=(a.sign==1?A:S)[t.form[5+j]][M[pow3[exponent]][coeff[1][a.q][j]]];')
t=t.replace('p>=16000||p<7','(p!=2 && p!=5)')
Path('both-quadratic-cert.cpp').write_text(t)
