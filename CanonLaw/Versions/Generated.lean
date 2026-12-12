import CanonLaw.Versions.Basic

namespace CanonLaw.VersionData

open CanonLaw.Versions

/-- Hashes and selection metadata only; no source text or legal-force assertion. -/
def registrySha256 : String := "c81cc2ee2612a64bde888a01b58fe99041da539f88fb73265e37d3e800906f63"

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
  { key := "CIC:1684:whole:mitis_iudex_2015", provision := "CIC:1684:whole:all", effectiveDay := some 735940, supersedes := [] }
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
