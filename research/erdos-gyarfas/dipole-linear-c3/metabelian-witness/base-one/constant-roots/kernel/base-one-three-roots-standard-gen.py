# Emit independent reflected Lean data.  Requires base-one-three-roots.py.
from collections import Counter
import runpy
import sys

if "exclusion" not in globals():
    globals().update({k:v for k,v in runpy.run_path(sys.argv[1]).items() if not k.startswith("__")})

ALL_TESTS=ZERO_TESTS+FINAL_TESTS
entries=[]
entry_idx={}
def proof_ref(rows):
    coords=[tuple(sorted({row[d] for row in rows if row[d]})) for d in range(3)]
    for k in range(1,len(rows)+1):
        for d,ll in enumerate(coords):
            for ps in combinations(ll,k):
                c=exclusion(ps)
                if c is not None:
                    if ps not in entry_idx:
                        entry_idx[ps]=len(entries)
                        entries.append((ps,c))
                    return d,entry_idx[ps]
    return None

def frac_trace(w,d,r):
    powers=((0,0,1),(0,1,0),(0,1,1))[d]
    shifts=((0,1,0),(0,0,1),(0,1,0))[d]
    p=trim((r,))
    e=0
    answer=[]
    for j,label in enumerate(WORDS[w]):
        answer.append((p,e))
        a=int(label);delta=powers[a];c=shifts[a]
        if j%2:
            p=add(p,(0,)*e+(-c,))
            e+=delta
        else:
            p=add((0,)*delta+p,(0,)*e+(c,))
    return answer

def row_data(test):
    w,*roots=test
    tf=[frac_trace(w,d,r) for d,r in enumerate(roots)]
    independent=[trace(WORDS[w],d,r) for d,r in enumerate(roots)]
    for i,j in PAIRS:
        raw=[]; norms=[]
        for tr,check in zip(tf,independent):
            p,k=tr[i]; q,l=tr[j]
            res=add((0,)*l+p,scale((0,)*k+q,-1))
            f,a,b=strip_factors(res)
            neg=bool(f and f[-1]<0)
            f=scale(f,-1) if neg else f
            assert f==normalize_difference(check[i],check[j])
            raw.append(res)
            norms.append((f,a,b,neg))
        yield tuple(norms)

def lean(x):
    if isinstance(x, bool):
        return str(x).lower()
    if isinstance(x,int):
        return str(x) if x>=0 else "("+str(x)+")"
    return "["+",".join(map(lean,x))+"]"

def tup(*xs):
    return "⟨"+",".join(xs)+"⟩"

def rowlean(row):
    a,b,c=row
    return "(" + lean(a)+","+lean(b)+","+lean(c) + ")"

def reflean(ref):
    return tup(*map(str,ref))

def oblean(ob):
    ps,data=ob
    D,main,mods=data
    n2=0
    while D%2==0:
        D//=2
        n2+=1
    cs=[]
    for n,a,b,w,co in mods:
        while D%n==0:
            D//=n
            cs.append(tup(lean(n),lean(a),lean(b),lean(w),lean(co)))
    assert D==1
    return tup(lean(ps),tup("0","0",str(n2),"["+",".join(cs)+"]",lean(main)))

def build_table():
    tbl=[]
    for test in ALL_TESTS:
        kept=[];where={};filters=[]
        for norms in row_data(test):
            row=tuple(n[0] for n in norms)
            ref=proof_ref([row])
            if ref is not None:
                tag=(True,ref)
            else:
                if row not in where:
                    where[row]=len(kept)
                    kept.append(row)
                tag=(False,where[row])
            filters.append((norms,tag))
        assert tuple(sorted(tuple((p,) if p else () for p in row) for row in kept))==rows(test)
        tbl.append((test,kept,filters))
    counts=Counter()
    plan=[]
    for a in tbl[0][1]:
        branch=[]
        for b in tbl[1][1]:
            ref=proof_ref([a,b])
            if ref is not None:
                branch.append((True,ref))
                continue
            for i,(_,qs,_) in enumerate(tbl[2:]):
                rr=[proof_ref([a,b,q]) for q in qs]
                if None not in rr:
                    counts[i]+=1
                    branch.append((False,(i,rr)))
                    break
            else:
                raise AssertionError(('branch unsolved',a,b))
        plan.append(branch)
    assert sum(counts.values())==260
    print('generated',len(entries),'arithmetic identities,',sum(len(f) for t,k,f in tbl),
          'original row certificates,',sum(len(r) for r in plan),'zero-root paired rows; route counts',
          sorted(counts.items()),file=sys.stderr)
    return tbl,plan

def emit(tbl,plan):
    print("import BaseOneCatalogueChecker\n\nnamespace BaseOneCatalogue\n\n"
          "set_option maxRecDepth 65536\nset_option maxHeartbeats 0")
    # Each explicit family is one definition; partition the computational proof.
    print("def entries : Array Entry := #[")
    print(",\n".join(map(oblean,entries)))
    print("]\n")
    for i,(t,allowed,filters) in enumerate(tbl):
        w,*vals=t
        print("def test"+str(i)+" : ReducedTest :=")
        print("⟨"+tup(lean(bool(w)),*map(lean,vals))+",#[")
        print(",\n".join(map(rowlean,allowed)))
        print("],[")
        for j,(ns,tag) in enumerate(filters):
            norm="("+",".join(tup(*(lean(x) for x in n)) for n in ns)+")"
            target=(".inr "+reflean(tag[1])) if tag[0] else (".inl "+str(tag[1]))
            print(tup(norm,target)+("," if j+1<len(filters) else ""))
        print("]⟩\n")
    print("def alternatives : Array ReducedTest := #["+
          ",".join("test"+str(i) for i in range(2,len(tbl)))+"]")
    for i,branches in enumerate(plan):
        print("def routes"+str(i)+" : List Route := [")
        for j,(dead,d) in enumerate(branches):
            term=(".inl "+reflean(d)) if dead else (".inr ("+str(d[0])+",["+
                  ",".join(map(reflean,d[1]))+"])")
            print(term+("," if j+1<len(branches) else ""))
        print("]")
    print("def plan : List (List Route) := ["+
          ",".join("routes"+str(i) for i in range(len(plan)))+"]")
    print("def checkedData : Bool :=")
    print("  entries.toList.all Entry.valid && test0.valid entries && test1.valid entries &&")
    print("  alternatives.toList.all (fun t => t.valid entries) &&")
    print("  checkAllRoutes entries alternatives test1.allowed.toList test0.allowed.toList plan")
    print("end BaseOneCatalogue")


def compact_refs(tbl,plan):
    from collections import defaultdict
    from heapq import heapify, heappush, heappop
    jobs=[]
    def choices(rows):
        R=[]
        V=[tuple(sorted({r[d] for r in rows if r[d]})) for d in range(3)]
        for d,ps in enumerate(V):
            for k in range(1,len(ps)+1):
                for subset in combinations(ps,k):
                    cert=exclusion(subset)
                    if cert is None:continue
                    if subset not in entry_idx:
                        entry_idx[subset]=len(entries)
                        entries.append((subset,cert))
                    R.append((d,entry_idx[subset]))
        assert R
        return tuple(R)
    def job(rows):
        i=len(jobs);jobs.append(choices(rows));return i
    reduced=[]
    for test,allowed,filters in tbl:
        A=[]
        for norms,(dead,target) in filters:
            A.append((norms,(dead,job([tuple(n[0] for n in norms)]) if dead else target)))
        reduced.append((test,allowed,A))
    P=[]
    for a,rr in zip(tbl[0][1],plan):
        got=[]
        for b,(d,opt) in zip(tbl[1][1],rr):
            if d: got.append((True,job([a,b])))
            else:
                k,old=opt
                got.append((False,(k,[job([a,b,c]) for c in tbl[2+k][1]])))
        P.append(got)
    occurs=defaultdict(set)
    for i,refs in enumerate(jobs):
        for _,k in refs:occurs[k].add(i)
    counts={k:len(v) for k,v in occurs.items()}
    heap=[(-n,k) for k,n in counts.items()]
    heapify(heap)
    result={}
    winner=[]
    while len(result)<len(jobs):
        minus,k=heappop(heap);n=-minus
        if n!=counts[k]:continue
        assert n
        winner.append(k)
        for i in occurs[k]:
            if i in result:continue
            result[i]=next(r for r in jobs[i] if r[1]==k)
            for used in {k for _,k in jobs[i]}:
                counts[used]-=1
                heappush(heap,(-counts[used],used))
    for (_,_,fs) in reduced:
        for i,(n,(d,j)) in enumerate(fs):
            if d:fs[i]=(n,(d,result[j]))
    for rs in P:
        for i,(d,opt) in enumerate(rs):
            if d:rs[i]=(d,result[opt])
            else:rs[i]=(d,(opt[0],[result[j] for j in opt[1]]))
    print('compact',len(winner),'actual certificates cover',len(jobs),'stamp checks',file=sys.stderr)
    return reduced,P

def emit_standard(tbl,plan,part):
    used=set()
    for _,_,fs in tbl:
        for _,(dead,target) in fs:
            if dead:used.add(target[1])
    for rs in plan:
        for dead,target in rs:
            if dead:used.add(target[1])
            else:used.update(j for k,j in target[1])
    print("standard kernel uses",len(used),"of",len(entries),"computed entries",file=sys.stderr)

    def eref(ref):
        d,j=ref
        assert j in used
        return tup(str(d),"e"+str(j))

    def foldproof(names, tail):
        for n in names[::-1]:
            tail="Bool.and_eq_true_iff.mpr ⟨"+n+", "+tail+"⟩"
        return tail

    def chunks(xs,n):
        return [xs[i:i+n] for i in range(0,len(xs),n)]

    def filt_data(j,fs):
        for i,(ns,tag) in enumerate(fs):
            norm="("+",".join(tup(*(lean(x) for x in n)) for n in ns)+")"
            target=(".inr "+eref(tag[1])) if tag[0] else (".inl "+str(tag[1]))
            print(tup(norm,target)+("," if i+1<len(fs) else ""))

    imports={"deck":"BaseOneCatalogueStandard","tables":"BaseOneKernelDeck",
             "routes":"BaseOneKernelTables","terminal":"BaseOneKernelRoutes"}
    if part!="all":print("import "+imports[part],"\n")
    print("noncomputable section\nnamespace BaseOneCatalogue.Standard\n"
          "set_option maxRecDepth 8192\nset_option maxHeartbeats 0")
    if part in ("deck","all"):
        for j in sorted(used):
            print(f"def e{j} : CertifiedEntry := ⟨"+oblean(entries[j])+",by decide +kernel⟩")

    if part in ("tables","all"):
        for i,(test,rows,filters) in enumerate(tbl):
            w,*roots=test
            print(f"def spec{i} : Test := "+tup(lean(bool(w)),*map(lean,roots)))
            print(f"def allowed{i} : Array Row := #[")
            print(",\n".join(map(rowlean,rows)))
            print("]")
            fs=chunks(filters,12)
            print(f"def ft{i}_0 : List Row := spec{i}.rows")
            vnames=[]
            for j,f in enumerate(fs):
                key=f"f{i}_{j}"
                vnames.append(key+"_ok")
                print(f"def {key} : List FilterProof := [")
                filt_data(j,f)
                print("]")
                print(f"def ft{i}_{j+1} : List Row := ft{i}_{j}.drop {key}.length")
                print(f"theorem {key}_ok : checkFilters allowed{i} (ft{i}_{j}.take {key}.length) {key}=true := by decide +kernel")
            print(f"theorem ft{i}_end : (ft{i}_{len(fs)}).isEmpty=true := by decide +kernel")
            print(f"def fc{i} : List (List FilterProof) := ["+
                ",".join(f"f{i}_{j}" for j in range(len(fs)))+"]")
            print(f"def test{i} : ReducedTest := ⟨spec{i},allowed{i},fc{i}.flatten⟩")
            print(f"theorem test{i}_ok : test{i}.valid=true :=")
            print(f"  checkChunks_sound allowed{i} spec{i}.rows fc{i} ("+
              foldproof(vnames,f"ft{i}_end")+")")
        print("def alternatives : Array ReducedTest := #["+
              ",".join("test"+str(i) for i in range(2,len(tbl)))+"]")
        print("theorem alternatives_ok : ∀ t ∈ alternatives.toList, t.valid=true := "
              "List.all_eq_true.mp ("
              +foldproof([f"test{i}_ok" for i in range(2,len(tbl))],"rfl")+")")

    if part in ("routes","all"):
        print("def aTail0 : List Row := allowed0.toList")
        print("def bRows : List Row := allowed1.toList")
        for i,rts in enumerate(plan):
            print(f"def aTail{i+1} : List Row := aTail{i}.drop 1")
            print(f"def a{i} : Row := aTail{i}.head!")
            print(f"def bt{i}_0 : List Row := bRows")
            rr=chunks(rts,5)
            vnames=[]
            for j,group in enumerate(rr):
                key=f"r{i}_{j}"
                vnames.append(key+"_ok")
                print(f"def {key} : List Route := [")
                for k,(dead,d) in enumerate(group):
                    term=(".inl "+eref(d)) if dead else (".inr ("+str(d[0])+",["+
                        ",".join(map(eref,d[1]))+"])")
                    print(term+("," if k+1<len(group) else ""))
                print("]")
                print(f"def bt{i}_{j+1} : List Row := bt{i}_{j}.drop {key}.length")
                print(f"theorem {key}_ok : checkRoutes alternatives a{i} (bt{i}_{j}.take {key}.length) {key}=true := by decide +kernel")
            print(f"theorem bt{i}_end : (bt{i}_{len(rr)}).isEmpty=true := by decide +kernel")
            print(f"def rc{i} : List (List Route) := ["+
                ",".join(f"r{i}_{j}" for j in range(len(rr)))+"]")
            print(f"theorem route{i}_ok : checkRoutes alternatives a{i} bRows rc{i}.flatten=true :=")
            print(f"  routeChunks_sound alternatives a{i} bRows rc{i} ("+
                foldproof(vnames,f"bt{i}_end")+")")
        print(f"theorem aTail_end : aTail{len(plan)}=[] := by decide +kernel")
        print("def plan : List (List Route) := ["+
              ",".join(f"rc{i}.flatten" for i in range(len(plan)))+"]")
        print("theorem plan_ok : checkAllRoutes alternatives bRows aTail0 plan = true :=")
        print("  "+foldproof([f"route{i}_ok" for i in range(len(plan))],"rfl"))

    if part in ("terminal","all"):
        print("""
theorem universal_roots : UniversalRoots := by
  intro K₁ K₂ K₃ _ _ _ x y z hx hy hz
  obtain ⟨t,ht,hs⟩ := certificate_gives_root x y z test0 test1 alternatives plan
    test0_ok test1_ok alternatives_ok plan_ok hx hy hz
  refine ⟨t.test.word,t.test.a,t.test.b,t.test.c,?_,hs⟩
  cases h : t.test.second <;> simp [Test.word,h]

open OrderTwoRecover BaseOneCoefficient
universe u

theorem odd_base_one_has_c32 {F : Type u} [AddCommGroup F] [Finite F]
    (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F) (hodd : Odd (Nat.card F))
    (hA : ∀ x, A.run x=T x+a) (hB : ∀ x, B.run x=S x+b)
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x) (hab : ∀ x, A.run x ≠ B.run x)
    (htrans : ∀ x, Transports A B (0 : F) x) : BaseOneTape.HasMarkedCycle A B 32 :=
  odd_base_one_has_c32_of_roots T S universal_roots A B a b hodd hA hB ha hb hab htrans

#print axioms universal_roots
#print axioms odd_base_one_has_c32
        """)
    print("end BaseOneCatalogue.Standard\nend")

if __name__=="__main__":
    part=sys.argv[2]
    table,plan=compact_refs(*build_table())
    emit_standard(table,plan,part)
