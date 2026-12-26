import HubRangeJoin
import R430
import R433
import R436
import R439
import R442
import R445
import R448
import R451
import R454
import R457
import R460
import R463
import R466
import R469
import R472
import R475
import R478
import R481
import R484
import R487
namespace HubEndpointCheck
theorem rowsGroup04 : rows 430 489=true := (rows_join (l:=430) (m:=459) (h:=489) (by decide) (by decide) (rows_join (l:=430) (m:=444) (h:=459) (by decide) (by decide) (rows_join (l:=430) (m:=435) (h:=444) (by decide) (by decide) (rows_join (l:=430) (m:=432) (h:=435) (by decide) (by decide) checkedR430 checkedR433) (rows_join (l:=436) (m:=438) (h:=444) (by decide) (by decide) checkedR436 (rows_join (l:=439) (m:=441) (h:=444) (by decide) (by decide) checkedR439 checkedR442))) (rows_join (l:=445) (m:=450) (h:=459) (by decide) (by decide) (rows_join (l:=445) (m:=447) (h:=450) (by decide) (by decide) checkedR445 checkedR448) (rows_join (l:=451) (m:=453) (h:=459) (by decide) (by decide) checkedR451 (rows_join (l:=454) (m:=456) (h:=459) (by decide) (by decide) checkedR454 checkedR457)))) (rows_join (l:=460) (m:=474) (h:=489) (by decide) (by decide) (rows_join (l:=460) (m:=465) (h:=474) (by decide) (by decide) (rows_join (l:=460) (m:=462) (h:=465) (by decide) (by decide) checkedR460 checkedR463) (rows_join (l:=466) (m:=468) (h:=474) (by decide) (by decide) checkedR466 (rows_join (l:=469) (m:=471) (h:=474) (by decide) (by decide) checkedR469 checkedR472))) (rows_join (l:=475) (m:=480) (h:=489) (by decide) (by decide) (rows_join (l:=475) (m:=477) (h:=480) (by decide) (by decide) checkedR475 checkedR478) (rows_join (l:=481) (m:=483) (h:=489) (by decide) (by decide) checkedR481 (rows_join (l:=484) (m:=486) (h:=489) (by decide) (by decide) checkedR484 checkedR487)))))
#print axioms rowsGroup04
end HubEndpointCheck
