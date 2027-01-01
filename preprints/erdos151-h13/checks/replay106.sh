#!/usr/bin/env bash
# Fresh replay in an empty directory with existing pinned dependencies.
set -euo pipefail
umask 077
ulimit -c 0
if [[ ( $# != 1 && $# != 2 ) || ( $# == 2 && $2 != --sources ) || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay106.sh /absolute/new-scratch [--sources]' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$scratch"
export TMPDIR=$scratch
mkdir gen
drivers=(four104 four105 ledger105 reduced105 result106 weak106)
root=RamseyWeak106
audit=Audit106
if [[ ${ERDOS151_TRANCHE-106} == 10[789] || ${ERDOS151_TRANCHE-106} == 11[01] ]]; then
    drivers+=(finish107)
    root=RamseyFinish107
    audit=Audit107
fi
if [[ ${ERDOS151_TRANCHE-106} == 10[89] || ${ERDOS151_TRANCHE-106} == 11[01] ]]; then
    drivers+=(weakfinish108 orders108 pattern108 ring108 short108)
    root=RamseyShort108
    audit=Audit108
fi
if [[ ${ERDOS151_TRANCHE-106} == 109 || ${ERDOS151_TRANCHE-106} == 11[01] ]]; then
    drivers+=(apply109)
    root=RamseyApply109
    audit=Audit109
fi
if [[ ${ERDOS151_TRANCHE-106} == 11[01] ]]; then
    drivers+=(endpoint132_110 apply110 cover110)
    root=RamseyCover110
    audit=Audit110
    python3 -IB "$checks/sparse110.py" --emit "$scratch/gen" > sparse.out
fi
if [[ ${ERDOS151_TRANCHE-106} == 111 ]]; then
    drivers+=(apply111)
    root=RamseyApply111
    audit=Audit111
fi
for driver in "${drivers[@]}"; do
    python3 -IB "$checks/$driver.py" > "gen/Ramsey${driver^}.lean"
done
python3 -IB "$checks/scope104.py" "$scratch/gen" --roots "$root" > modules
if [[ ${2-} == --sources ]]; then
    echo "Source inspection only. No Lean build or axiom audit."
    wc -l modules
    echo 'Forbidden tokens in this import closure: 0'
    sha256sum modules gen/*.lean
    (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Census,Charge,Double,Gain}106.lean)
    if [[ $audit == Audit10[789] || $audit == Audit11[01] ]]; then
        (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Few,Witness}107.lean)
    fi
    if [[ $audit == Audit10[89] || $audit == Audit11[01] ]]; then
        (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Radius,SixLower,SixUpper,Short}108.lean)
    fi
    if [[ $audit == Audit109 || $audit == Audit11[01] ]]; then
        (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Contact,Holes,Linked,Pairs,Windows}109.lean)
    fi
    if [[ $audit == Audit11[01] ]]; then
        (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Blank,Contact,FortyTwo,Linked,LinkedGraph,LinkedRows,PocketCover,PocketPrices,Sparse}110.lean)
    fi
    if [[ $audit == Audit111 ]]; then
        (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Blank,Quiet,Separation,Tie,Window}111.lean)
    fi
    exit 0
fi
test -n "$LEAN_PATH"
export LEAN_PATH="$scratch/olean:$LEAN_PATH"
LEAN106=$(command -v "${LEAN:-lean}")
test -x "$LEAN106"
export LEAN106
lean="$scratch/serial"
cat > "$lean" <<'EOF'
#!/usr/bin/env bash
set -eu
[[ $4 == -M && $5 == 24576 ]]
exec "$LEAN106" -M24576 "${@:1:3}" "${@:6}"
EOF
chmod 700 "$lean"
python3 -IB "$checks/build101.py" --checkout "$checkout/lean" --scratch "$scratch" \
    --gen "$scratch/gen" --workers 1 --lean "$lean" --list modules | tee build.out

named=(Erdos151.Census106.{below,censusBySize,census} Erdos151.census106
       Erdos151.Gain106.{overlap_sum,union_size,partners,total}
       Erdos151.Double106.Layout.{unique,five,hit,high,incompatible}
       Erdos151.MarkSums.{endpoint131_local,Price106.layout,Price106.heavy,endpoint132_local}
       Erdos151.Charge106.{charge,payment}
       Erdos151.Weak106.{no_low,limits,Limits.budget,estimates}
       Erdos151.MarkSums.{Accounts106.lower,Endpoint100.upper106,nineteen106,endpoint131_charged,endpoint131_two})
if [[ $audit == Audit10[789] || $audit == Audit11[01] ]]; then
    named+=(Erdos151.Few107.{room,capacity,bank,reverse,inequality,few}
            Erdos151.Witness107.{payment,targets,layer}
            Erdos151.few107 Erdos151.MarkSums.{endpoint131_107,split107,endpoint131_rows})
fi
if [[ $audit == Audit10[89] || $audit == Audit11[01] ]]; then
    named+=(Erdos151.Radius108.{total,minimum,slots,far_cost,near_cost,no_six,seven}
            Erdos151.MarkSums.{limits108,rows_of_targets108,endpoint131_rows108}
            Erdos151.MarkSums.{order_range108,floors108,orders108,forty108,endpoint131_prices108}
            Erdos151.MarkSums.Pattern108.{private_hits,quiet,total,consequence,comparison}
            Erdos151.MarkSums.{endpoint132_pattern,clean108,labels108,filter108,endpoint131_radius,split108,endpoint131_short}
            Erdos151.MarkSums.Short108.{budget,lower,upper,short_row})
fi
if [[ $audit == Audit109 || $audit == Audit11[01] ]]; then
    named+=(Erdos151.Contact109.{of_pair,contact,contact258}
            Erdos151.Windows109.{no84,floor85,marked}
            Erdos151.Linked109.{pay,repeat_cost,edge_case,cover,nine,impossible}
            Erdos151.Holes109.{price,groups,parts,one_group,obstruction,seventeen,separate}
            Erdos151.Pairs109.{pair,lower,omit_one,impossible})
fi
if [[ $audit == Audit11[01] ]]; then
    named+=(Erdos151.Windows109.{need,reverse}
            Erdos151.Blank110.{rate,Data.member,Data.tight,Data.five,Data.erase}
            Erdos151.MarkSums.Short108.row_upper
            Erdos151.MarkSums.FortyTwo110.{single,prices,total,charge,forced,count}
            Erdos151.ActiveCuts.RowMasks.PocketPrices110.{upper,spoke}
            Erdos151.PocketCover110.{no_blank,blank,contact,through,short,pass{0..30}}
            Erdos151.Contact110.{firstEq,firstCheck,left,secondEq,secondCheck,right,contact,contact258}
            Erdos151.Sparse110.{transfer,test,both}
            Erdos151.Linked110.{Labels.partners,fours,Labels.fan,Labels.lower,Labels.contacts,Labels.nine}
            Erdos151.LinkedRows110.{matching,Data.partner,Data.linked,Data.side,Data.nine,Data.impossible}
            Erdos151.LinkedGraph110.{shared,frequency,length,counts,overlap,good,unlinked}
            Erdos151.MarkSums.{sparse110,clean110,endpoint131_shared,endpoint131_110,Bridge132_110.order,Bridge132_110.prices,endpoint132_110})
fi
if [[ $audit == Audit111 ]]; then
    named+=(Erdos151.Quiet111.{indicator,hits,many,cut,extend,nonseven,window,impossible}
            Erdos151.Separation111.{degree_sum,impossible}
            Erdos151.Blank111.{four,price}
            Erdos151.MarkSums.{unmarked111,endpoint131_111,endpoint132_111})
fi
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name "$audit" --roots "$root" --list "modules" --named "$(IFS=,; echo "${named[*]}")" | tee audit.out
