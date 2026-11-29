cd /tmp/d6; ulimit -v 1200000
for c in "13 5 5 16" "18 6 5 16" "15 9 6 20" "7 6 6 21" "8 6 6 21" "10 6 6 21" "12 6 6 21" "9 9 6 21" "12 12 6 21" "16 8 6 21"; do
  set -- $c; timeout 90 nice -n 19 python3 probe.py $c || echo "{\"n\":$1,\"r0\":$2,\"D\":$3,\"T\":$4,\"status\":\"TIMEOUT90/rc$?\"}"
done
echo PROBE_DONE
