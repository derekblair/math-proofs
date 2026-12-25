import HubRangeJoin
import R937
import R938
import R939
import R940
import R941
import R942
import R943
import R944
import R945
import R946
import R947
import R948
import R949
import R950
import R951
import R952
import R953
import R954
import R955
import R956
namespace HubEndpointCheck
theorem rowsGroup22 : rows 937 956=true := (rows_join (l:=937) (m:=946) (h:=956) (by decide) (by decide) (rows_join (l:=937) (m:=941) (h:=946) (by decide) (by decide) (rows_join (l:=937) (m:=938) (h:=941) (by decide) (by decide) (rows_join (l:=937) (m:=937) (h:=938) (by decide) (by decide) checkedR937 checkedR938) (rows_join (l:=939) (m:=939) (h:=941) (by decide) (by decide) checkedR939 (rows_join (l:=940) (m:=940) (h:=941) (by decide) (by decide) checkedR940 checkedR941))) (rows_join (l:=942) (m:=943) (h:=946) (by decide) (by decide) (rows_join (l:=942) (m:=942) (h:=943) (by decide) (by decide) checkedR942 checkedR943) (rows_join (l:=944) (m:=944) (h:=946) (by decide) (by decide) checkedR944 (rows_join (l:=945) (m:=945) (h:=946) (by decide) (by decide) checkedR945 checkedR946)))) (rows_join (l:=947) (m:=951) (h:=956) (by decide) (by decide) (rows_join (l:=947) (m:=948) (h:=951) (by decide) (by decide) (rows_join (l:=947) (m:=947) (h:=948) (by decide) (by decide) checkedR947 checkedR948) (rows_join (l:=949) (m:=949) (h:=951) (by decide) (by decide) checkedR949 (rows_join (l:=950) (m:=950) (h:=951) (by decide) (by decide) checkedR950 checkedR951))) (rows_join (l:=952) (m:=953) (h:=956) (by decide) (by decide) (rows_join (l:=952) (m:=952) (h:=953) (by decide) (by decide) checkedR952 checkedR953) (rows_join (l:=954) (m:=954) (h:=956) (by decide) (by decide) checkedR954 (rows_join (l:=955) (m:=955) (h:=956) (by decide) (by decide) checkedR955 checkedR956)))))
#print axioms rowsGroup22
end HubEndpointCheck
