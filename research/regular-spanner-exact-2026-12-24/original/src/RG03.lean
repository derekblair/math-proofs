import HubRangeJoin
import R370
import R373
import R376
import R379
import R382
import R385
import R388
import R391
import R394
import R397
import R400
import R403
import R406
import R409
import R412
import R415
import R418
import R421
import R424
import R427
namespace HubEndpointCheck
theorem rowsGroup03 : rows 370 429=true := (rows_join (l:=370) (m:=399) (h:=429) (by decide) (by decide) (rows_join (l:=370) (m:=384) (h:=399) (by decide) (by decide) (rows_join (l:=370) (m:=375) (h:=384) (by decide) (by decide) (rows_join (l:=370) (m:=372) (h:=375) (by decide) (by decide) checkedR370 checkedR373) (rows_join (l:=376) (m:=378) (h:=384) (by decide) (by decide) checkedR376 (rows_join (l:=379) (m:=381) (h:=384) (by decide) (by decide) checkedR379 checkedR382))) (rows_join (l:=385) (m:=390) (h:=399) (by decide) (by decide) (rows_join (l:=385) (m:=387) (h:=390) (by decide) (by decide) checkedR385 checkedR388) (rows_join (l:=391) (m:=393) (h:=399) (by decide) (by decide) checkedR391 (rows_join (l:=394) (m:=396) (h:=399) (by decide) (by decide) checkedR394 checkedR397)))) (rows_join (l:=400) (m:=414) (h:=429) (by decide) (by decide) (rows_join (l:=400) (m:=405) (h:=414) (by decide) (by decide) (rows_join (l:=400) (m:=402) (h:=405) (by decide) (by decide) checkedR400 checkedR403) (rows_join (l:=406) (m:=408) (h:=414) (by decide) (by decide) checkedR406 (rows_join (l:=409) (m:=411) (h:=414) (by decide) (by decide) checkedR409 checkedR412))) (rows_join (l:=415) (m:=420) (h:=429) (by decide) (by decide) (rows_join (l:=415) (m:=417) (h:=420) (by decide) (by decide) checkedR415 checkedR418) (rows_join (l:=421) (m:=423) (h:=429) (by decide) (by decide) checkedR421 (rows_join (l:=424) (m:=426) (h:=429) (by decide) (by decide) checkedR424 checkedR427)))))
#print axioms rowsGroup03
end HubEndpointCheck
