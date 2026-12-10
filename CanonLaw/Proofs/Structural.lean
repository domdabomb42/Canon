import CanonLaw.BookI.Generated
import CanonLaw.BookII.Generated
import CanonLaw.BookIII.Generated
import CanonLaw.BookIV.Generated
import CanonLaw.BookV.Generated
import CanonLaw.BookVI.Generated
import CanonLaw.BookVII.Generated

namespace CanonLaw.Proofs

/-- These equalities inspect the generated canon arrays. They do not certify source accuracy or law. -/
theorem bookIChunk1_covers :
    (CanonLaw.BookI.chunk1.toList.map (·.number)) = (List.range 80).map (· + 1) := by
  decide

theorem bookIChunk2_covers :
    (CanonLaw.BookI.chunk2.toList.map (·.number)) = (List.range 80).map (· + 81) := by
  decide

theorem bookIChunk3_covers :
    (CanonLaw.BookI.chunk3.toList.map (·.number)) = (List.range 43).map (· + 161) := by
  decide

theorem bookIIChunk1_covers :
    (CanonLaw.BookII.chunk1.toList.map (·.number)) = (List.range 80).map (· + 204) := by
  decide

theorem bookIIChunk2_covers :
    (CanonLaw.BookII.chunk2.toList.map (·.number)) = (List.range 80).map (· + 284) := by
  decide

theorem bookIIChunk3_covers :
    (CanonLaw.BookII.chunk3.toList.map (·.number)) = (List.range 80).map (· + 364) := by
  decide

theorem bookIIChunk4_covers :
    (CanonLaw.BookII.chunk4.toList.map (·.number)) = (List.range 80).map (· + 444) := by
  decide

theorem bookIIChunk5_covers :
    (CanonLaw.BookII.chunk5.toList.map (·.number)) = (List.range 80).map (· + 524) := by
  decide

theorem bookIIChunk6_covers :
    (CanonLaw.BookII.chunk6.toList.map (·.number)) = (List.range 80).map (· + 604) := by
  decide

theorem bookIIChunk7_covers :
    (CanonLaw.BookII.chunk7.toList.map (·.number)) = (List.range 63).map (· + 684) := by
  decide

theorem bookIIIChunk1_covers :
    (CanonLaw.BookIII.chunk1.toList.map (·.number)) = (List.range 80).map (· + 747) := by
  decide

theorem bookIIIChunk2_covers :
    (CanonLaw.BookIII.chunk2.toList.map (·.number)) = (List.range 7).map (· + 827) := by
  decide

theorem bookIVChunk1_covers :
    (CanonLaw.BookIV.chunk1.toList.map (·.number)) = (List.range 80).map (· + 834) := by
  decide

theorem bookIVChunk2_covers :
    (CanonLaw.BookIV.chunk2.toList.map (·.number)) = (List.range 80).map (· + 914) := by
  decide

theorem bookIVChunk3_covers :
    (CanonLaw.BookIV.chunk3.toList.map (·.number)) = (List.range 80).map (· + 994) := by
  decide

theorem bookIVChunk4_covers :
    (CanonLaw.BookIV.chunk4.toList.map (·.number)) = (List.range 80).map (· + 1074) := by
  decide

theorem bookIVChunk5_covers :
    (CanonLaw.BookIV.chunk5.toList.map (·.number)) = (List.range 80).map (· + 1154) := by
  decide

theorem bookIVChunk6_covers :
    (CanonLaw.BookIV.chunk6.toList.map (·.number)) = (List.range 20).map (· + 1234) := by
  decide

theorem bookVChunk1_covers :
    (CanonLaw.BookV.chunk1.toList.map (·.number)) = (List.range 57).map (· + 1254) := by
  decide

theorem bookVIChunk1_covers :
    (CanonLaw.BookVI.chunk1.toList.map (·.number)) = (List.range 80).map (· + 1311) := by
  decide

theorem bookVIChunk2_covers :
    (CanonLaw.BookVI.chunk2.toList.map (·.number)) = (List.range 9).map (· + 1391) := by
  decide

theorem bookVIIChunk1_covers :
    (CanonLaw.BookVII.chunk1.toList.map (·.number)) = (List.range 80).map (· + 1400) := by
  decide

theorem bookVIIChunk2_covers :
    (CanonLaw.BookVII.chunk2.toList.map (·.number)) = (List.range 80).map (· + 1480) := by
  decide

theorem bookVIIChunk3_covers :
    (CanonLaw.BookVII.chunk3.toList.map (·.number)) = (List.range 80).map (· + 1560) := by
  decide

theorem bookVIIChunk4_covers :
    (CanonLaw.BookVII.chunk4.toList.map (·.number)) = (List.range 80).map (· + 1640) := by
  decide

theorem bookVIIChunk5_covers :
    (CanonLaw.BookVII.chunk5.toList.map (·.number)) = (List.range 33).map (· + 1720) := by
  decide

end CanonLaw.Proofs
