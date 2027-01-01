"""Generate the contact trees. Run python3 -IB gen_contact.py OUTPUT_DIRECTORY."""
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_seven as check
import gen_cover as cover
import gen_leaves as leaves


def representative(number, groups, labels, tree):
    c = check.classes_of(7, groups, sorted(map(tuple, labels), key=lambda a: (len(a), a)))
    labs = list(c)
    index = {a: i for i, a in enumerate(labs)}
    name = f"contact{number}"
    out = leaves.config_lines(name, number, labs, list(c.values())) + leaves.plain_lines(name)
    base = leaves.classify_all(c)
    extra = list(check.contact_rows(c))
    count = 0

    def line(a, q, p, b):
        positions = [index[t] for t in check.inside(c, a)]
        return f".line 0 {index[a]} {positions} {q} ({p}) ({b})"

    def contact(row):
        # The blank loop fixes the coefficient of the induced mass. The
        # only other coefficient is on the edge from the class to the blanks.
        co, rel, rhs = row
        if len(co) == 1:
            (_, a), = co
            assert rel == ">=" and rhs % c[a] == 0
            return line(a, 0, -1, rhs // c[a])
        a, = [a for a in c if len(a) >= 2 and set(check.mass_row(c, a)) == set(co)]
        mass = co[(), ()]
        assert mass % c[a] == rhs % c[a] == 0
        return line(a, mass // c[a], mass - co[(), a], rhs // c[a])

    def entry(i, negative, path):
        if i < len(base):
            kind, rel = base[i]
            assert negative == (rel != ">=")
            key = leaves.index_kind(kind, labs, index, len(labs))
            return f".basic (.{('neg' if rel == '=' else 'pos')} ({key}))"
        i -= len(base)
        if i < len(extra):
            assert not negative
            return contact(extra[i])
        return path[i - len(extra)][negative]

    def node(t, path, assumptions):
        nonlocal count
        if "farkas" in t:
            terms = [(i, Fraction(m)) for i, m in t["farkas"]]
            den = lcm(*(m.denominator for _, m in terms))
            rows = []
            for i, m in terms:
                e = entry(i, m < 0, path)
                if e is not None:
                    rows.append(f"({e}, {int(abs(m) * den)})")
            key = f"{name}Leaf{count}"
            count += 1
            out.extend([f"def {key} : List (Contact.Entry {name}.n × ℤ) :=",
                        "  [ " + ",\n    ".join(rows) + " ]", "",
                        f"theorem {key}_closed : Contact.Closed {name} {assumptions} :=",
                        f"  Contact.leaf {key} (by decide +kernel) (by decide +kernel)", ""])
            return key + "_closed"
        if "split" in t:
            a = tuple(t["split"])
            assert c[a] == 1 and [v for v, _ in t["branches"]] == list(range(4))
            i, j = 0, index[a]
        else:
            i, j = (index[tuple(u)] for u in t["var"])

        def branch(k, history):
            lo = f".pos (.le {i} {j} {k})"
            hi = f".pos (.ge {i} {j} {k})"
            below = f"({lo} :: {history})"
            above = f"({hi} :: {history})"
            if "split" in t:
                def equality(d):
                    # At zero the lower row is nonnegativity. At three
                    # the upper row is the universal degree bound.
                    lower = None if d == 0 else f".basic (.pos (.ge {i} {j} {d-1}))"
                    upper = line(a, 0, 1, -3) if d == 3 else f".basic (.pos (.le {i} {j} {d}))"
                    return path + [(lower, upper)]
                left = node(t["branches"][k][1], equality(k), below)
                right = (branch(k+1, above) if k < 2 else
                         node(t["branches"][3][1], equality(3), above))
            else:
                left = node(t["low"], path + [(None, f".basic ({lo})")], below)
                right = node(t["high"], path + [(f".basic ({hi})", None)], above)
            return f"(Contact.branch {i} {j} {k} {left} {right})"
        return branch(t.get("at", 0), assumptions)

    proof = node(tree, [], "[]")
    sparse = cover.sparse(7, groups, labels)
    pairs = ", ".join(f"({m}, {n})" for m, n in sparse.items())
    out.extend([f"theorem {name}_dead : Cnt.Dead 262 [{pairs}] :=",
                f"  Contact.dead {name}_plainE (by decide +kernel) {proof}",
                f"    (ms := {list(sparse)}) (ss := {list(sparse.values())})",
                "    (by decide +kernel) rfl (by decide +kernel)", ""])
    return out, count


def main(target):
    target.mkdir(parents=True, exist_ok=True)
    entries = [e for e in json.loads((HERE / "seven_remaining.json").read_text()) if "contacts" in e[2]]
    assert len(entries) == 105
    imports, proofs = [], []
    for k, (groups, labels, t) in enumerate(entries):
        mod = f"RamseyContactProof{k:02d}"
        number = 15778 + k
        body, n = representative(number, groups, labels, t["contacts"])
        text = ["import MathProofs.Erdos151.RamseyContactCertificate", "",
                "namespace Erdos151", "", "set_option maxRecDepth 4096", "",
                *body, "end Erdos151", ""]
        (target / (mod + ".lean")).write_text("\n".join(text))
        imports.append(f"import MathProofs.Erdos151.{mod}")
        proofs.append(f"  case{number} := contact{number}_dead")
        print(mod, n, "leaves")
    text = ["import MathProofs.Erdos151.RamseySevenPending", *imports, "", "namespace Erdos151", "",
            "theorem Cnt.contact_cases : Cnt.ContactCases where", *proofs, "", "end Erdos151", ""]
    (target / "RamseyContactProofs.lean").write_text("\n".join(text))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
