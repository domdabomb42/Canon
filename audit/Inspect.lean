import CanonLaw

#print axioms CanonLaw.BookI.Preliminary.major_iff_not_minor
#print axioms CanonLaw.Proofs.idsChunk1_covers
#print axioms CanonLaw.Proofs.idsChunk2_covers
#print axioms CanonLaw.Proofs.idsChunk3_covers
#print axioms CanonLaw.Proofs.idsChunk4_covers
#print axioms CanonLaw.Proofs.idsChunk5_covers
#print axioms CanonLaw.Proofs.idsChunk6_covers
#print axioms CanonLaw.Proofs.idsChunk7_covers
#print axioms CanonLaw.Proofs.idsChunk8_covers
#print axioms CanonLaw.Proofs.idsChunk9_covers
#print axioms CanonLaw.Proofs.idsChunk10_covers
#print axioms CanonLaw.Proofs.idsChunk11_covers
#print axioms CanonLaw.Proofs.idsChunk12_covers
#print axioms CanonLaw.Proofs.idsChunk13_covers
#print axioms CanonLaw.Proofs.idsChunk14_covers
#print axioms CanonLaw.Proofs.idsChunk15_covers
#print axioms CanonLaw.Proofs.idsChunk16_covers
#print axioms CanonLaw.Proofs.idsChunk17_covers
#print axioms CanonLaw.Proofs.idsChunk18_covers
#print axioms CanonLaw.Proofs.idsChunk19_covers
#print axioms CanonLaw.Proofs.idsChunk20_covers
#print axioms CanonLaw.Proofs.idsChunk21_covers
#print axioms CanonLaw.Proofs.idsChunk22_covers

def auditedCanons : Array CanonLaw.Canon := CanonLaw.BookI.canons ++ CanonLaw.BookII.canons ++ CanonLaw.BookIII.canons ++ CanonLaw.BookIV.canons ++ CanonLaw.BookV.canons ++ CanonLaw.BookVI.canons ++ CanonLaw.BookVII.canons
#eval ("canon_records", auditedCanons.size)
#eval ("clause_records", auditedCanons.foldl (fun n c => n + c.clauses.size) 0)
#eval ("ids_equal_1_through_1752", auditedCanons.toList.map (·.number) == (List.range 1752).map (· + 1))
#eval ("citation_records", CanonLaw.References.citations.size)
