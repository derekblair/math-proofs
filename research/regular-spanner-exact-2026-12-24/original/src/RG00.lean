import HubRangeJoin
import R39
import R51
import R61
import R71
import R81
import R91
import R101
import R111
import R121
import R131
import R141
import R151
import R161
import R171
import R181
import R191
import R196
import R201
import R206
import R211
namespace HubEndpointCheck
theorem rowsGroup00 : rows 39 215=true := (rows_join (l:=39) (m:=140) (h:=215) (by decide) (by decide) (rows_join (l:=39) (m:=90) (h:=140) (by decide) (by decide) (rows_join (l:=39) (m:=60) (h:=90) (by decide) (by decide) (rows_join (l:=39) (m:=50) (h:=60) (by decide) (by decide) checkedR39 checkedR51) (rows_join (l:=61) (m:=70) (h:=90) (by decide) (by decide) checkedR61 (rows_join (l:=71) (m:=80) (h:=90) (by decide) (by decide) checkedR71 checkedR81))) (rows_join (l:=91) (m:=110) (h:=140) (by decide) (by decide) (rows_join (l:=91) (m:=100) (h:=110) (by decide) (by decide) checkedR91 checkedR101) (rows_join (l:=111) (m:=120) (h:=140) (by decide) (by decide) checkedR111 (rows_join (l:=121) (m:=130) (h:=140) (by decide) (by decide) checkedR121 checkedR131)))) (rows_join (l:=141) (m:=190) (h:=215) (by decide) (by decide) (rows_join (l:=141) (m:=160) (h:=190) (by decide) (by decide) (rows_join (l:=141) (m:=150) (h:=160) (by decide) (by decide) checkedR141 checkedR151) (rows_join (l:=161) (m:=170) (h:=190) (by decide) (by decide) checkedR161 (rows_join (l:=171) (m:=180) (h:=190) (by decide) (by decide) checkedR171 checkedR181))) (rows_join (l:=191) (m:=200) (h:=215) (by decide) (by decide) (rows_join (l:=191) (m:=195) (h:=200) (by decide) (by decide) checkedR191 checkedR196) (rows_join (l:=201) (m:=205) (h:=215) (by decide) (by decide) checkedR201 (rows_join (l:=206) (m:=210) (h:=215) (by decide) (by decide) checkedR206 checkedR211)))))
#print axioms rowsGroup00
end HubEndpointCheck
