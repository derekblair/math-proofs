import HubRangeJoin
import R310
import R313
import R316
import R319
import R322
import R325
import R328
import R331
import R334
import R337
import R340
import R343
import R346
import R349
import R352
import R355
import R358
import R361
import R364
import R367
namespace HubEndpointCheck
theorem rowsGroup02 : rows 310 369=true := (rows_join (l:=310) (m:=339) (h:=369) (by decide) (by decide) (rows_join (l:=310) (m:=324) (h:=339) (by decide) (by decide) (rows_join (l:=310) (m:=315) (h:=324) (by decide) (by decide) (rows_join (l:=310) (m:=312) (h:=315) (by decide) (by decide) checkedR310 checkedR313) (rows_join (l:=316) (m:=318) (h:=324) (by decide) (by decide) checkedR316 (rows_join (l:=319) (m:=321) (h:=324) (by decide) (by decide) checkedR319 checkedR322))) (rows_join (l:=325) (m:=330) (h:=339) (by decide) (by decide) (rows_join (l:=325) (m:=327) (h:=330) (by decide) (by decide) checkedR325 checkedR328) (rows_join (l:=331) (m:=333) (h:=339) (by decide) (by decide) checkedR331 (rows_join (l:=334) (m:=336) (h:=339) (by decide) (by decide) checkedR334 checkedR337)))) (rows_join (l:=340) (m:=354) (h:=369) (by decide) (by decide) (rows_join (l:=340) (m:=345) (h:=354) (by decide) (by decide) (rows_join (l:=340) (m:=342) (h:=345) (by decide) (by decide) checkedR340 checkedR343) (rows_join (l:=346) (m:=348) (h:=354) (by decide) (by decide) checkedR346 (rows_join (l:=349) (m:=351) (h:=354) (by decide) (by decide) checkedR349 checkedR352))) (rows_join (l:=355) (m:=360) (h:=369) (by decide) (by decide) (rows_join (l:=355) (m:=357) (h:=360) (by decide) (by decide) checkedR355 checkedR358) (rows_join (l:=361) (m:=363) (h:=369) (by decide) (by decide) checkedR361 (rows_join (l:=364) (m:=366) (h:=369) (by decide) (by decide) checkedR364 checkedR367)))))
#print axioms rowsGroup02
end HubEndpointCheck
