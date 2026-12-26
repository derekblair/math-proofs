import HubRangeJoin
import R216
import R221
import R226
import R231
import R236
import R241
import R246
import R251
import R256
import R261
import R266
import R271
import R276
import R281
import R286
import R291
import R296
import R301
import R304
import R307
namespace HubEndpointCheck
theorem rowsGroup01 : rows 216 309=true := (rows_join (l:=216) (m:=265) (h:=309) (by decide) (by decide) (rows_join (l:=216) (m:=240) (h:=265) (by decide) (by decide) (rows_join (l:=216) (m:=225) (h:=240) (by decide) (by decide) (rows_join (l:=216) (m:=220) (h:=225) (by decide) (by decide) checkedR216 checkedR221) (rows_join (l:=226) (m:=230) (h:=240) (by decide) (by decide) checkedR226 (rows_join (l:=231) (m:=235) (h:=240) (by decide) (by decide) checkedR231 checkedR236))) (rows_join (l:=241) (m:=250) (h:=265) (by decide) (by decide) (rows_join (l:=241) (m:=245) (h:=250) (by decide) (by decide) checkedR241 checkedR246) (rows_join (l:=251) (m:=255) (h:=265) (by decide) (by decide) checkedR251 (rows_join (l:=256) (m:=260) (h:=265) (by decide) (by decide) checkedR256 checkedR261)))) (rows_join (l:=266) (m:=290) (h:=309) (by decide) (by decide) (rows_join (l:=266) (m:=275) (h:=290) (by decide) (by decide) (rows_join (l:=266) (m:=270) (h:=275) (by decide) (by decide) checkedR266 checkedR271) (rows_join (l:=276) (m:=280) (h:=290) (by decide) (by decide) checkedR276 (rows_join (l:=281) (m:=285) (h:=290) (by decide) (by decide) checkedR281 checkedR286))) (rows_join (l:=291) (m:=300) (h:=309) (by decide) (by decide) (rows_join (l:=291) (m:=295) (h:=300) (by decide) (by decide) checkedR291 checkedR296) (rows_join (l:=301) (m:=303) (h:=309) (by decide) (by decide) checkedR301 (rows_join (l:=304) (m:=306) (h:=309) (by decide) (by decide) checkedR304 checkedR307)))))
#print axioms rowsGroup01
end HubEndpointCheck
