#include "controls.hpp"
#include <cstdio>
#include <fstream>
#include <set>
#include <omp.h>
using namespace wheel;
using List=vector<Row>;
double start=omp_get_wtime();

List expand(const System& s, const List& frontier, const List& old) {
    // Only distinct nontrivial images survive in memory.
    set<Row> unique;
    int64_t maps=0, zero=0, literal=0;
    for (auto& x : frontier) for (auto& y : s.orbit(x)) {
        for (auto& step : s.steps) {
            ++maps;
            Row z=apply_map(step,y);
            if (z.empty()) { ++zero; continue; }
            z=s.canon(z);
            if (binary_search(old.begin(),old.end(),z)) ++literal;
            else unique.insert(move(z));
        }
    }
    List next;
    next.reserve(unique.size());
    while (!unique.empty()) next.push_back(move(unique.extract(unique.begin()).value()));
    cout<<" maps="<<maps<<" zero="<<zero<<" literal="<<literal
        <<" distinct="<<next.size()<<flush;
    return next;
}

List outside(const List& tests, const Index& B, bool prune, int tries) {
    vector<char> keep(tests.size());
    int64_t modular=0, maxden=0, retried=0;
    #pragma omp parallel reduction(+:modular,retried) reduction(max:maxden)
    {
        Search search;
        #pragma omp for schedule(dynamic,32)
        for (int i=0; i<int(tests.size()); ++i) {
            auto& x=tests[i];
            auto ids=B.candidates(x);
            if (prune) erase_if(ids,[&](int id){return B.rows[id]==x;});
            keep[i]=true;
            for (int v=0; v<tries; ++v) if (search.inside(x,B,ids,v)) {
                keep[i]=false;
                modular+=search.modular;
                retried+=(v>0);
                maxden=max(maxden,search.den);
                break;
            }
        }
    }
    List left;
    for (size_t i=0; i<tests.size(); ++i) if (keep[i]) left.push_back(tests[i]);
    cout<<(prune?" kept=":" unresolved=")<<left.size();
    if (!prune && tries>1)
        cout<<" certified="<<tests.size()-left.size()<<" modular="<<modular
            <<" rescaled="<<retried<<" maxden="<<maxden;
    cout<<flush;
    return left;
}

void save(const string& path, const List& rows, const List& frontier, int round) {
    ofstream out;
    out.exceptions(ios::failbit | ios::badbit);
    out.open(path+".tmp");
    out<<round<<' '<<rows.size()<<'\n';
    for (auto& x : rows) {
        out<<binary_search(frontier.begin(),frontier.end(),x)<<' '<<x.size();
        for (auto [i,v] : x) out<<' '<<i<<' '<<v;
        out<<'\n';
    }
    out.close();
    require(rename((path+".tmp").c_str(),path.c_str())==0,"checkpoint");
}
int restore(const string& path, List& rows, List& frontier) {
    ifstream in(path);
    in.exceptions(ios::failbit | ios::badbit);
    int round,count;
    in>>round>>count;
    for (int i=0; i<count; ++i) {
        int fresh,n;
        in>>fresh>>n;
        require(n>=1 && n<=D,"checkpoint width");
        Row x(n);
        int prev=-1;
        for (auto& [j,v] : x) {
            in>>j>>v;
            require(prev<j && j<D && v>0,"checkpoint entry");
            prev=j;
        }
        if (fresh) frontier.push_back(x);
        rows.push_back(move(x));
    }
    require(is_sorted(rows.begin(),rows.end()),"checkpoint order");
    return round;
}
void stats(const System& s, const List& rows, const List& frontier) {
    int count=0, mx=0, width=0;
    int64_t mass=0;
    for (auto& x : rows) {
        count+=s.orbit(x).size();
        int64_t total=0;
        for (auto [i,v] : x) {mx=max(mx,v); total+=v;}
        mass=max(mass,total);
        width=max(width,int(x.size()));
    }
    cout<<" full="<<count<<" reps="<<rows.size()<<" max="<<mx<<" mass="<<mass
        <<" width="<<width<<" frontier="<<frontier.size()<<" sec="<<omp_get_wtime()-start<<endl;
}

void audit(const System& s, const List& rows) {
    controls(s);
    require(!rows.empty() && adjacent_find(rows.begin(),rows.end())==rows.end(),"nonempty distinct rays");
    for (auto& y:s.seeds)
        require(binary_search(rows.begin(),rows.end(),s.canon(y)),"missing seed");
    int largest=0;
    for (auto& x:rows) {
        int g=0;
        for (auto [i,v]:x) {g=gcd(g,v); largest=max(largest,v);}
        require(g==1 && s.canon(x)==x,"canonical representative");
    }
    Index B(rows,s);
    auto sorted=B.rows;
    sort(sorted.begin(),sorted.end(),dense_less);
    string hash=digest(sorted);
    cout<<"seeds="<<s.seeds.size()<<" sha256="<<hash<<endl;
    require(adjacent_find(sorted.begin(),sorted.end())==sorted.end(),"orbits overlap");
    if (hash!=expected) cout<<"HOLD digest differs"<<endl;
    cout<<"closure"<<flush;
    List targets=expand(s,rows,rows);
    List left=outside(targets,B,false,3);
    cout<<" sec="<<omp_get_wtime()-start<<endl;
    if (!left.empty()) cerr<<"unresolved target"<<repr(left.front())<<endl;
    require(hash==expected && rows.size()==28493 && sorted.size()==111881 && largest==1787,
            "author list comparison");
    sweep(s,rows,sorted);
    require(targets.size()==617918 && left.empty(),"unverified closure");
    cout<<"COMPUTATIONAL PASS sec="<<omp_get_wtime()-start<<endl;
}

int main(int argc, char** argv) try {
    if (argc!=3 || !set<string>{"grow","resume","audit"}.contains(argv[1])) {
        cerr<<"usage: cross grow|resume|audit checkpoint-path"<<endl;
        return 2;
    }
    const System s;
    string mode=argv[1];
    List rows, frontier;
    int round=0;
    if (mode=="grow") {
        set<Row> initial;
        for (auto& y:s.seeds) initial.insert(s.canon(y));
        rows.assign(initial.begin(),initial.end());
        frontier=rows;
    } else round=restore(argv[2],rows,frontier);
    stats(s,rows,frontier);
    if (mode=="audit") {
        audit(s,rows);
        return 0;
    }
    // All maps of unchanged rays were included earlier. Keeping old rows
    // in the pool makes the represented cones monotone under inclusion.
    while (!frontier.empty() && round<18) {
        cout<<"r"<<++round<<flush;
        List targets=expand(s,frontier,rows);
        List add=outside(targets,Index(rows,s),false,1);
        List pool=rows;
        pool.insert(pool.end(),add.begin(),add.end());
        sort(pool.begin(),pool.end());
        // A simultaneous discard cannot delete any vertex of the finite
        // convex hull obtained by normalizing the distinct rays to unit mass.
        List next=outside(pool,Index(pool,s),true,3);
        frontier.clear();
        set_difference(next.begin(),next.end(),rows.begin(),rows.end(),back_inserter(frontier));
        rows=move(next);
        save(argv[2],rows,frontier,round);
        stats(s,rows,frontier);
    }
    if (!frontier.empty()) {
        cerr<<"HOLD growth limit reached, checkpoint saved"<<endl;
        return 2;
    }
    audit(s,rows);
}
catch (const exception& ex) {
    cerr<<"check stopped: "<<ex.what()<<endl;
    return 1;
}
