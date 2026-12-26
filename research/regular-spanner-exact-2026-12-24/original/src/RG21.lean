import HubRangeJoin
import R917
import R918
import R919
import R920
import R921
import R922
import R923
import R924
import R925
import R926
import R927
import R928
import R929
import R930
import R931
import R932
import R933
import R934
import R935
import R936
namespace HubEndpointCheck
theorem rowsGroup21 : rows 917 936=true := (rows_join (l:=917) (m:=926) (h:=936) (by decide) (by decide) (rows_join (l:=917) (m:=921) (h:=926) (by decide) (by decide) (rows_join (l:=917) (m:=918) (h:=921) (by decide) (by decide) (rows_join (l:=917) (m:=917) (h:=918) (by decide) (by decide) checkedR917 checkedR918) (rows_join (l:=919) (m:=919) (h:=921) (by decide) (by decide) checkedR919 (rows_join (l:=920) (m:=920) (h:=921) (by decide) (by decide) checkedR920 checkedR921))) (rows_join (l:=922) (m:=923) (h:=926) (by decide) (by decide) (rows_join (l:=922) (m:=922) (h:=923) (by decide) (by decide) checkedR922 checkedR923) (rows_join (l:=924) (m:=924) (h:=926) (by decide) (by decide) checkedR924 (rows_join (l:=925) (m:=925) (h:=926) (by decide) (by decide) checkedR925 checkedR926)))) (rows_join (l:=927) (m:=931) (h:=936) (by decide) (by decide) (rows_join (l:=927) (m:=928) (h:=931) (by decide) (by decide) (rows_join (l:=927) (m:=927) (h:=928) (by decide) (by decide) checkedR927 checkedR928) (rows_join (l:=929) (m:=929) (h:=931) (by decide) (by decide) checkedR929 (rows_join (l:=930) (m:=930) (h:=931) (by decide) (by decide) checkedR930 checkedR931))) (rows_join (l:=932) (m:=933) (h:=936) (by decide) (by decide) (rows_join (l:=932) (m:=932) (h:=933) (by decide) (by decide) checkedR932 checkedR933) (rows_join (l:=934) (m:=934) (h:=936) (by decide) (by decide) checkedR934 (rows_join (l:=935) (m:=935) (h:=936) (by decide) (by decide) checkedR935 checkedR936)))))
#print axioms rowsGroup21
end HubEndpointCheck
