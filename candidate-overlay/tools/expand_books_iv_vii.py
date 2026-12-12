"""Extend the prior overlay with source-scoped candidate fragments; no automatic certification."""
import csv,json,collections,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]; R=ROOT/'review'
old=list(csv.DictReader((R/'provision-ledger.csv').open())); oldmap={(int(x['canon']),x['provision']):x for x in old}
existing={(int(a),b):(c,d,e) for a,b,c,d,e in (x.split('|',4) for x in (R/'rules.tsv').read_text().splitlines())}
new=collections.defaultdict(list); lines=[]
for l in (R/'book-iv-vii-additions.tsv').read_text().splitlines():
    n,p,name,args,expr,note=l.split('|',5); n=int(n)
    assert (n,name) not in existing,(n,name)
    lines.append('|'.join([str(n),name,args,expr.strip(),f'{p}: {note}']));new[n,p].append(name)
    existing[n,name]=(args,expr,note)
# Explicit inventory corrections. Parent list headings retained as a local record, not an independent statute.
items={874:{'p1':5},883:{'main':3},999:{'main':2},1041:{'main':6},1042:{'main':3},1047:{'p2':3},1050:{'main':3},1051:{'main':2},1071:{'p1':7},1125:{'main':3},1196:{'main':3},1202:{'main':4},1504:{'main':4},1512:{'main':5},1518:{'main':2},1572:{'main':4},1594:{'main':3},1611:{'main':4},1620:{'main':8},1622:{'main':6},1629:{'main':5},1641:{'main':4},1672:{'main':3},1720:{'main':3}}
replace={878:['main'],1176:['p1','p2','p3'],1177:['p1','p2','p3'],1183:['p1','p2','p3'],1607:['main'],1645:['p1','p2','p2i1','p2i2','p2i3','p2i4','p2i5'],1663:['p1','p2']}
corr=json.loads((R/'reviewed-subdivision-corrections.json').read_text()); h=json.loads((R/'historical-subdivision-encoding.json').read_text()); enc=''.join(h['encoded'])
for n in set(items)|set(replace):
    historical=h['patterns'][int(enc[2*(n-1):2*n],36)].split(',');cur=replace.get(n,[x['provision'] for x in old if int(x['canon'])==n]); out=[]
    for p in cur:
        if 'i' in p and p.split('i')[0] in items.get(n,{}):continue
        out.append(p)
        if p in items.get(n,{}):out.extend(p+'i'+str(j) for j in range(1,items[n][p]+1))
    corr[str(n)]={'historical':historical,'reviewed':out,'basis':'Subdivision observed in Vatican English witness or 2016 Latin instrument; full version/fingerprint reconciliation pending.'}
# Hand-selected existing local declarations, no inference from a parent heading to its items.
links={
(874,'p1i2'):['sponsorAgeGate'],(874,'p1i5'):['notParentGate'],(878,'main'):['notificationDuty'],(883,'maini3'):['deathFaculty'],(999,'maini2'):['priestOilBlessingException'],(1041,'maini6'):['reservedActIrregularity'],(1042,'maini1'):['marriedManImpediment'],(1044,'p2i1'):['exerciseImpeded'],(1047,'p4'):['ordinaryDispensationGate'],(1051,'maini1'):['rectorTestimonyDuty'],(1071,'p1'):['specialAssistanceGate'],(1078,'p1'):['ordinaryImpedimentDispensationGate'],(1078,'p3'):['nonDispensableConsanguinity'],(1105,'p4'):['proxyRevocationInvalidity'],(1108,'p1'):['ordinaryFormGate'],(1111,'p2'):['generalDelegationFormGate'],(1112,'p1'):['layAssistanceDelegationGate'],(1116,'p1'):['witnessOnlyException'],(1125,'main'):['mixedPermissionGate'],(1127,'p1'):['easternMixedValidityFormGate'],(1176,'p3'):['cremationProhibition'],(1177,'p2'):['otherFuneralChurchGate'],(1183,'p1'):['catechumenFuneralAssimilation'],(1184,'p1'):['funeralExclusionGate'],(1190,'p2'):['relicAlienationValidityGate'],(1191,'p3'):['vowNullity'],(1192,'p1'):['publicVowClassification'],(1199,'p2'):['proxyOathInvalidity'],(1200,'p2'):['oathNullity'],(1201,'p2'):['oathNonReinforcement'],(1215,'p1'):['constructionPermissionGate'],(1217,'p1'):['dedicationBlessingDuty'],(1220,'p1'):['preservationDuty'],(1222,'p2'):['graveCauseRelegationGate'],(1224,'p1'):['oratoryPermissionGate'],(1232,'p1'):['diocesanShrineStatuteCompetence'],(1234,'p2'):['votiveOfferingProtectionDuty'],(1235,'p1'):['fixedAltarClassification'],(1236,'p2'):['movableAltarMaterialGate'],(1237,'p1'):['altarDedicationGate'],(1238,'p2'):['altarStatusNotLostByRelegation'],(1239,'p2'):['massOnAltarBar'],(1240,'p2'):['individualGraveBlessingDuty'],(1241,'p1'):['cemeteryEntitlement'],(1244,'p2'):['diocesanSpecialDayGate'],(1246,'p2'):['conferenceFeastChangeGate'],(1248,'p1'):['attendanceSatisfies'],(1594,'maini2'):['petitionerRenunciationPresumption'],(1607,'main'):['definitiveSentenceClass'],(1620,'maini1'):['absoluteIncompetenceIrremediableNullity'],(1620,'maini7'):['defenseDenialIrremediableNullity'],(1622,'maini2'):['missingReasonsRemediableNullity'],(1629,'maini1'):['papalSignaturaAppealBar'],(1641,'maini1'):['concordantSentenceFinalityGround'],(1645,'p1'):['restitutioGate'],(1663,'p2'):['oralHearingPresenceRight'],(1672,'main'):['territorialForum'],(1720,'main'):['extrajudicialDecreeGate']}
# Explicitly confirm provenance of previously generated, single-provision candidates from selected witness ranges.
# The candidate rules are not an exhaustive interpretation. No blanket promotion of all remaining hints.
for n in [834,835,836,837,838,839,840,841,842,843,844,850,852,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,879,880,881,882,884,885,886,887,888,889,890,891,892,893,894,895,896,900,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,959,960,961,962,963,964,965,966,967,998,1000,1001,1002,1003,1004,1005,1006,1007,1043,1045,1046,1048,1049,1052,1053,1054,1068,1069,1070,1072,1076,1077,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1097,1098,1099,1100,1101,1102,1103,1104,1106,1107,1110,1113,1114,1115,1117,1118,1119,1120,1121,1122,1123,1124,1126,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1178,1179,1180,1181,1182,1185,1186,1187,1188,1189,1193,1194,1195,1197,1198,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1216,1218,1219,1221,1223,1225,1226,1227,1228,1229,1230,1231,1233,1242,1243,1245,1247,1249,1250,1251,1252,1253,1402,1425,1426,1427,1428,1431,1444,1445,1446,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1501,1502,1503,1504,1505,1509,1510,1511,1513,1514,1515,1516,1517,1519,1531,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,1547,1566,1567,1568,1569,1570,1571,1573,1574,1575,1576,1577,1595,1596,1597,1598,1599,1600,1609,1610,1612,1613,1614,1615,1616,1617,1618,1619,1621,1623,1624,1625,1626,1627,1628,1638,1639,1640,1642,1643,1644,1650,1651,1652,1653,1654,1655,1656,1657,1658,1659,1660,1661,1662,1664,1665,1666,1667,1668,1669,1670,1671,1673,1674,1675,1676,1677,1678,1687,1688,1689,1690,1691,1692,1693,1694,1695,1696,1697,1698,1699,1717,1718,1719,1721,1722,1723,1724,1725,1726,1727,1732,1733,1734,1735,1736,1737,1738,1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752]:
    # Only single record main: the source passage was consulted in this session,
    # but precise semantic correspondence and completeness remain unapproved.
    ps=corr.get(str(n),{}).get('reviewed',[x['provision'] for x in old if int(x['canon'])==n])
    if ps==['main'] and oldmap.get((n,'main'),{}).get('candidate_rules'):
        links.setdefault((n,'main'),oldmap[n,'main']['candidate_rules'].split(';'))
path=R/'books-ii-vii-provision-map.tsv'; direct={}
for l in path.read_text().splitlines():
    if l and not l.startswith('#'):
        n,p,names,note=l.split('|',3);direct[int(n),p]=(names.split(','),note)
for n in set(items)|set(replace):
    valid=set(corr[str(n)]['reviewed'])
    for key in list(direct):
        if key[0]==n and key[1] not in valid:del direct[key]
changes=[]
for n in list(range(834,1254))+list(range(1400,1753)):
    ps=corr.get(str(n),{}).get('reviewed',[x['provision'] for x in old if int(x['canon'])==n])
    for p in ps:
        key=(n,p); prior=direct.get(key); names=list(prior[0]) if prior else []
        names.extend(links.get(key,[]));names.extend(new.get(key,[]))
        if p in items.get(n,{}):
            for j in range(1,items[n][p]+1):
                k=(n,p+'i'+str(j));names.extend(links.get(k,[]));names.extend(new.get(k,[]))
        names=list(dict.fromkeys(names)); assert all((n,x) in existing for x in names),(key,names)
        if not names or (prior and names==prior[0]):continue
        note='[candidate_review_only] Explicit local declaration assignment; witness consulted for new rules, older links are candidate associations only. No full bilingual/source-version or semantic certification.'
        direct[key]=(names,note);changes.append({'canon':n,'provision':p,'rules':names,'new_rules':new.get(key,[]),'note':note})
assert all(p in corr.get(str(n),{}).get('reviewed',[x['provision'] for x in old if int(x['canon'])==n]) for n,p in new)
with (R/'rules.tsv').open('a') as f:f.write(''.join(l+'\n' for l in lines))
(R/'reviewed-subdivision-corrections.json').write_text(json.dumps(corr,indent=2)+'\n')
path.write_text(''.join(f'{n}|{p}|{",".join(names)}|{note}\n' for (n,p),(names,note) in sorted(direct.items())))
(R/'books-iv-vii-mapping-changes.json').write_text(json.dumps(changes,indent=2)+'\n')
print('new rules',len(lines),'mapping changes',len(changes))
