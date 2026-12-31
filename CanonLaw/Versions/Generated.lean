import CanonLaw.Versions.Basic

namespace CanonLaw.VersionData

open CanonLaw.Versions

/-- Hashes and selection metadata only; no source text or legal-force assertion. -/
def registrySha256 : String := "39a05b0e33882ac61903fe47155c9a20b65eeed8dfd148b46bca7a3d882375fc"

def history : List Version := [
  { key := "CIC:237:p2:competentias_2022", provision := "CIC:237:p2:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:242:p1:competentias_2022", provision := "CIC:242:p1:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:265:whole:competentias_2022", provision := "CIC:265:whole:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:604:p3:competentias_2022", provision := "CIC:604:p3:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:686:p1:competentias_2022", provision := "CIC:686:p1:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:688:p2:competentias_2022", provision := "CIC:688:p2:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:699:p2:competentias_2022", provision := "CIC:699:p2:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:700:whole:competentias_2022", provision := "CIC:700:whole:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:775:p2:competentias_2022", provision := "CIC:775:p2:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:1308:whole:competentias_2022", provision := "CIC:1308:whole:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:1310:whole:competentias_2022", provision := "CIC:1310:whole:all", effectiveDay := some 738201, supersedes := [] },
  { key := "CIC:700:whole:expedit_2023", provision := "CIC:700:whole:all", effectiveDay := some 738647, supersedes := ["CIC:700:whole:competentias_2022"] },
  { key := "CIC:695:p1:recognitum_2022", provision := "CIC:695:p1:all", effectiveDay := some 738271, supersedes := [] },
  { key := "CIC:838:whole:magnum_principium_2017", provision := "CIC:838:whole:all", effectiveDay := some 736603, supersedes := [] },
  { key := "CIC:1675:whole:mitis_iudex_2015", provision := "CIC:1675:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1677:whole:mitis_iudex_2015", provision := "CIC:1677:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1684:whole:mitis_iudex_2015", provision := "CIC:1684:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1671:whole:mitis_iudex_2015", provision := "CIC:1671:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1672:whole:mitis_iudex_2015", provision := "CIC:1672:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1673:whole:mitis_iudex_2015", provision := "CIC:1673:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1674:whole:mitis_iudex_2015", provision := "CIC:1674:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1676:whole:mitis_iudex_2015", provision := "CIC:1676:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1678:whole:mitis_iudex_2015", provision := "CIC:1678:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1679:whole:mitis_iudex_2015", provision := "CIC:1679:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1680:whole:mitis_iudex_2015", provision := "CIC:1680:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1681:whole:mitis_iudex_2015", provision := "CIC:1681:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1682:whole:mitis_iudex_2015", provision := "CIC:1682:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1683:whole:mitis_iudex_2015", provision := "CIC:1683:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1685:whole:mitis_iudex_2015", provision := "CIC:1685:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1686:whole:mitis_iudex_2015", provision := "CIC:1686:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1687:whole:mitis_iudex_2015", provision := "CIC:1687:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1688:whole:mitis_iudex_2015", provision := "CIC:1688:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1689:whole:mitis_iudex_2015", provision := "CIC:1689:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1690:whole:mitis_iudex_2015", provision := "CIC:1690:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1691:whole:mitis_iudex_2015", provision := "CIC:1691:whole:all", effectiveDay := some 735940, supersedes := [] },
  { key := "CIC:1311:whole:pascite_gregem_dei_2021", provision := "CIC:1311:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1312:whole:pascite_gregem_dei_2021", provision := "CIC:1312:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1313:whole:pascite_gregem_dei_2021", provision := "CIC:1313:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1314:whole:pascite_gregem_dei_2021", provision := "CIC:1314:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1315:whole:pascite_gregem_dei_2021", provision := "CIC:1315:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1316:whole:pascite_gregem_dei_2021", provision := "CIC:1316:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1317:whole:pascite_gregem_dei_2021", provision := "CIC:1317:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1318:whole:pascite_gregem_dei_2021", provision := "CIC:1318:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1319:whole:pascite_gregem_dei_2021", provision := "CIC:1319:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1320:whole:pascite_gregem_dei_2021", provision := "CIC:1320:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1321:whole:pascite_gregem_dei_2021", provision := "CIC:1321:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1322:whole:pascite_gregem_dei_2021", provision := "CIC:1322:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1323:whole:pascite_gregem_dei_2021", provision := "CIC:1323:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1324:whole:pascite_gregem_dei_2021", provision := "CIC:1324:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1325:whole:pascite_gregem_dei_2021", provision := "CIC:1325:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1326:whole:pascite_gregem_dei_2021", provision := "CIC:1326:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1327:whole:pascite_gregem_dei_2021", provision := "CIC:1327:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1328:whole:pascite_gregem_dei_2021", provision := "CIC:1328:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1329:whole:pascite_gregem_dei_2021", provision := "CIC:1329:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1330:whole:pascite_gregem_dei_2021", provision := "CIC:1330:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1331:whole:pascite_gregem_dei_2021", provision := "CIC:1331:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1332:whole:pascite_gregem_dei_2021", provision := "CIC:1332:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1333:whole:pascite_gregem_dei_2021", provision := "CIC:1333:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1334:whole:pascite_gregem_dei_2021", provision := "CIC:1334:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1335:whole:pascite_gregem_dei_2021", provision := "CIC:1335:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1336:whole:pascite_gregem_dei_2021", provision := "CIC:1336:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1337:whole:pascite_gregem_dei_2021", provision := "CIC:1337:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1338:whole:pascite_gregem_dei_2021", provision := "CIC:1338:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1339:whole:pascite_gregem_dei_2021", provision := "CIC:1339:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1340:whole:pascite_gregem_dei_2021", provision := "CIC:1340:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1341:whole:pascite_gregem_dei_2021", provision := "CIC:1341:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1342:whole:pascite_gregem_dei_2021", provision := "CIC:1342:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1343:whole:pascite_gregem_dei_2021", provision := "CIC:1343:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1344:whole:pascite_gregem_dei_2021", provision := "CIC:1344:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1345:whole:pascite_gregem_dei_2021", provision := "CIC:1345:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1346:whole:pascite_gregem_dei_2021", provision := "CIC:1346:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1347:whole:pascite_gregem_dei_2021", provision := "CIC:1347:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1348:whole:pascite_gregem_dei_2021", provision := "CIC:1348:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1349:whole:pascite_gregem_dei_2021", provision := "CIC:1349:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1350:whole:pascite_gregem_dei_2021", provision := "CIC:1350:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1351:whole:pascite_gregem_dei_2021", provision := "CIC:1351:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1352:whole:pascite_gregem_dei_2021", provision := "CIC:1352:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1353:whole:pascite_gregem_dei_2021", provision := "CIC:1353:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1354:whole:pascite_gregem_dei_2021", provision := "CIC:1354:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1355:whole:pascite_gregem_dei_2021", provision := "CIC:1355:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1356:whole:pascite_gregem_dei_2021", provision := "CIC:1356:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1357:whole:pascite_gregem_dei_2021", provision := "CIC:1357:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1358:whole:pascite_gregem_dei_2021", provision := "CIC:1358:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1359:whole:pascite_gregem_dei_2021", provision := "CIC:1359:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1360:whole:pascite_gregem_dei_2021", provision := "CIC:1360:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1361:whole:pascite_gregem_dei_2021", provision := "CIC:1361:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1362:whole:pascite_gregem_dei_2021", provision := "CIC:1362:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1363:whole:pascite_gregem_dei_2021", provision := "CIC:1363:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1364:whole:pascite_gregem_dei_2021", provision := "CIC:1364:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1365:whole:pascite_gregem_dei_2021", provision := "CIC:1365:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1366:whole:pascite_gregem_dei_2021", provision := "CIC:1366:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1367:whole:pascite_gregem_dei_2021", provision := "CIC:1367:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1368:whole:pascite_gregem_dei_2021", provision := "CIC:1368:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1369:whole:pascite_gregem_dei_2021", provision := "CIC:1369:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1370:whole:pascite_gregem_dei_2021", provision := "CIC:1370:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1371:whole:pascite_gregem_dei_2021", provision := "CIC:1371:whole:all", effectiveDay := some 738132, supersedes := ["CIC:1371:whole:ad_tuendam_fidem_1998"] },
  { key := "CIC:1372:whole:pascite_gregem_dei_2021", provision := "CIC:1372:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1373:whole:pascite_gregem_dei_2021", provision := "CIC:1373:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1374:whole:pascite_gregem_dei_2021", provision := "CIC:1374:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1375:whole:pascite_gregem_dei_2021", provision := "CIC:1375:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1376:whole:pascite_gregem_dei_2021", provision := "CIC:1376:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1377:whole:pascite_gregem_dei_2021", provision := "CIC:1377:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1378:whole:pascite_gregem_dei_2021", provision := "CIC:1378:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1379:whole:pascite_gregem_dei_2021", provision := "CIC:1379:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1380:whole:pascite_gregem_dei_2021", provision := "CIC:1380:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1381:whole:pascite_gregem_dei_2021", provision := "CIC:1381:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1382:whole:pascite_gregem_dei_2021", provision := "CIC:1382:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1383:whole:pascite_gregem_dei_2021", provision := "CIC:1383:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1384:whole:pascite_gregem_dei_2021", provision := "CIC:1384:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1385:whole:pascite_gregem_dei_2021", provision := "CIC:1385:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1386:whole:pascite_gregem_dei_2021", provision := "CIC:1386:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1387:whole:pascite_gregem_dei_2021", provision := "CIC:1387:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1388:whole:pascite_gregem_dei_2021", provision := "CIC:1388:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1389:whole:pascite_gregem_dei_2021", provision := "CIC:1389:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1390:whole:pascite_gregem_dei_2021", provision := "CIC:1390:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1391:whole:pascite_gregem_dei_2021", provision := "CIC:1391:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1392:whole:pascite_gregem_dei_2021", provision := "CIC:1392:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1393:whole:pascite_gregem_dei_2021", provision := "CIC:1393:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1394:whole:pascite_gregem_dei_2021", provision := "CIC:1394:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1395:whole:pascite_gregem_dei_2021", provision := "CIC:1395:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1396:whole:pascite_gregem_dei_2021", provision := "CIC:1396:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1397:whole:pascite_gregem_dei_2021", provision := "CIC:1397:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1398:whole:pascite_gregem_dei_2021", provision := "CIC:1398:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:1399:whole:pascite_gregem_dei_2021", provision := "CIC:1399:whole:all", effectiveDay := some 738132, supersedes := [] },
  { key := "CIC:694:whole:communis_vita_2019", provision := "CIC:694:whole:all", effectiveDay := some 737159, supersedes := [] },
  { key := "CIC:729:whole:communis_vita_2019", provision := "CIC:729:whole:all", effectiveDay := some 737159, supersedes := [] },
  { key := "CIC:579:whole:authenticum_charismatis_2020", provision := "CIC:579:whole:all", effectiveDay := some 737739, supersedes := [] },
  { key := "CIC:750:whole:ad_tuendam_fidem_1998", provision := "CIC:750:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1371:whole:ad_tuendam_fidem_1998", provision := "CIC:1371:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1008:whole:omnium_in_mentem_2009", provision := "CIC:1008:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1009:p3:omnium_in_mentem_2009", provision := "CIC:1009:p3:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1086:p1:omnium_in_mentem_2009", provision := "CIC:1086:p1:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1117:whole:omnium_in_mentem_2009", provision := "CIC:1117:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1124:whole:omnium_in_mentem_2009", provision := "CIC:1124:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:111:whole:de_concordia_2016", provision := "CIC:111:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:112:whole:de_concordia_2016", provision := "CIC:112:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:535:p2:de_concordia_2016", provision := "CIC:535:p2:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:868:p1i2:de_concordia_2016", provision := "CIC:868:p1:i2", effectiveDay := none, supersedes := [] },
  { key := "CIC:868:p3:de_concordia_2016", provision := "CIC:868:p3:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1108:p3:de_concordia_2016", provision := "CIC:1108:p3:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1109:whole:de_concordia_2016", provision := "CIC:1109:whole:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1111:p1:de_concordia_2016", provision := "CIC:1111:p1:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1112:p1:de_concordia_2016", provision := "CIC:1112:p1:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1116:p3:de_concordia_2016", provision := "CIC:1116:p3:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:1127:p1:de_concordia_2016", provision := "CIC:1127:p1:all", effectiveDay := none, supersedes := [] },
  { key := "CIC:230:p1:spiritus_domini_2021", provision := "CIC:230:p1:all", effectiveDay := some 737801, supersedes := [] },
  { key := "CIC:295:p1:prelatures_2023", provision := "CIC:295:p1:all", effectiveDay := some 738740, supersedes := [] },
  { key := "CIC:295:p2:prelatures_2023", provision := "CIC:295:p2:all", effectiveDay := some 738740, supersedes := [] },
  { key := "CIC:296:whole:prelatures_2023", provision := "CIC:296:whole:all", effectiveDay := some 738740, supersedes := [] }
]

theorem canon700_before_recorded_history :
    ((select history "CIC:700:whole:all" 738200).map (·.key)) = none := by
  decide

theorem canon700_2022_boundary :
    ((select history "CIC:700:whole:all" 738201).map (·.key)) = some "CIC:700:whole:competentias_2022" := by
  decide

theorem canon700_day_before_2023 :
    ((select history "CIC:700:whole:all" 738646).map (·.key)) = some "CIC:700:whole:competentias_2022" := by
  decide

theorem canon700_2023_boundary :
    ((select history "CIC:700:whole:all" 738647).map (·.key)) = some "CIC:700:whole:expedit_2023" := by
  decide

theorem canon700_requested_snapshot :
    ((select history "CIC:700:whole:all" 739960).map (·.key)) = some "CIC:700:whole:expedit_2023" := by
  decide

theorem canon695_publication_day :
    ((select history "CIC:695:p1:all" 738271).map (·.key)) = some "CIC:695:p1:recognitum_2022" := by
  decide

theorem code_identity_is_distinct :
    ((select history "CCEO:700:whole:all" 739960).map (·.key)) = none := by
  decide

theorem canon604_added_paragraph :
    ((select history "CIC:604:p3:all" 738201).map (·.key)) = some "CIC:604:p3:competentias_2022" := by
  decide

theorem canon838_before_recorded_effect :
    ((select history "CIC:838:whole:all" 736602).map (·.key)) = none := by
  decide

theorem canon838_2017_boundary :
    ((select history "CIC:838:whole:all" 736603).map (·.key)) = some "CIC:838:whole:magnum_principium_2017" := by
  decide

theorem canon695_before_publication :
    ((select history "CIC:695:p1:all" 738270).map (·.key)) = none := by
  decide

end CanonLaw.VersionData
