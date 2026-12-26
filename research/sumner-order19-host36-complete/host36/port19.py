from pathlib import Path
for f in ['leaf-stratum.cpp','score-repair.cpp','hall-heart.cpp']:
    s=Path('..',f).read_text()
    for x,y in (('N=18','N=19'),(',31,32};',',31,32,34};'),('(17+L)','(18+L)'),
       ('n=34,Q=34*33/2','n=36,Q=36*35/2'),('M>>16&3','M>>17&3'),
       ('M&131071','M&262143'),('M>>17))return false','M>>18))return false'),
       ('mean 16.5','mean 17.5'),('1ull<<34','1ull<<36'),('k+R<=33','k+R<=35'),
       ('33-(63-','35-(63-'),('req[u],17','req[u],18'),('34,true','36,true'),
       ('atoi(av[2]):34','atoi(av[2]):36')):
        s=s.replace(x,y)
    Path(f).write_text(s)
s=Path('../adaptive-centroid.js').read_text()
for x,y in [(',31,32];',',31,32,34];'),('length:18','length:19'),('1<<18)-1','1<<19)-1'),
            ('i<18;i++','i<19;i++'),('n.length!==34','n.length!==36'),
            ('not an 18-tree','not a 19-tree'),('length:17','length:18'),
            ('1<<17','1<<18'),('SEATS||34','SEATS||36')]:
    s=s.replace(x,y)
Path('adaptive19.js').write_text(s)
