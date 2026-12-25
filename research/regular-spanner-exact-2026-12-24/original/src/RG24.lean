import HubRangeJoin
import R977
import R978
import R979
import R980
import R981
import R982
import R983
import R984
import R985
import R986
import R987
import R988
import R989
import R990
import R991
import R992
import R993
import R994
import R995
import R996
namespace HubEndpointCheck
theorem rowsGroup24 : rows 977 996=true := (rows_join (l:=977) (m:=986) (h:=996) (by decide) (by decide) (rows_join (l:=977) (m:=981) (h:=986) (by decide) (by decide) (rows_join (l:=977) (m:=978) (h:=981) (by decide) (by decide) (rows_join (l:=977) (m:=977) (h:=978) (by decide) (by decide) checkedR977 checkedR978) (rows_join (l:=979) (m:=979) (h:=981) (by decide) (by decide) checkedR979 (rows_join (l:=980) (m:=980) (h:=981) (by decide) (by decide) checkedR980 checkedR981))) (rows_join (l:=982) (m:=983) (h:=986) (by decide) (by decide) (rows_join (l:=982) (m:=982) (h:=983) (by decide) (by decide) checkedR982 checkedR983) (rows_join (l:=984) (m:=984) (h:=986) (by decide) (by decide) checkedR984 (rows_join (l:=985) (m:=985) (h:=986) (by decide) (by decide) checkedR985 checkedR986)))) (rows_join (l:=987) (m:=991) (h:=996) (by decide) (by decide) (rows_join (l:=987) (m:=988) (h:=991) (by decide) (by decide) (rows_join (l:=987) (m:=987) (h:=988) (by decide) (by decide) checkedR987 checkedR988) (rows_join (l:=989) (m:=989) (h:=991) (by decide) (by decide) checkedR989 (rows_join (l:=990) (m:=990) (h:=991) (by decide) (by decide) checkedR990 checkedR991))) (rows_join (l:=992) (m:=993) (h:=996) (by decide) (by decide) (rows_join (l:=992) (m:=992) (h:=993) (by decide) (by decide) checkedR992 checkedR993) (rows_join (l:=994) (m:=994) (h:=996) (by decide) (by decide) checkedR994 (rows_join (l:=995) (m:=995) (h:=996) (by decide) (by decide) checkedR995 checkedR996)))))
#print axioms rowsGroup24
end HubEndpointCheck
