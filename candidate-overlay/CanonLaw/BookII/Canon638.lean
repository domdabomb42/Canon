import Std

namespace CanonLaw.BookII.Canon638

/- Canon 638: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§3–4: layered explicit permission gates. -/
def alienationGate (coveredTransaction : Bool) (superiorWrittenPermission : Bool) (councilConsent : Bool) (specialGoodsOrAboveLimit : Bool) (holySeePermission : Bool) (diocesanRightOr615 : Bool) (localOrdinaryWrittenConsent : Bool) : Bool :=
  (coveredTransaction && superiorWrittenPermission && councilConsent && ((!specialGoodsOrAboveLimit) || holySeePermission) && ((!diocesanRightOr615) || localOrdinaryWrittenConsent))

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alienationGate_blocked (coveredTransaction : Bool) (superiorWrittenPermission : Bool) (specialGoodsOrAboveLimit : Bool) (holySeePermission : Bool) (diocesanRightOr615 : Bool) (localOrdinaryWrittenConsent : Bool) :
    alienationGate coveredTransaction superiorWrittenPermission false specialGoodsOrAboveLimit holySeePermission diocesanRightOr615 localOrdinaryWrittenConsent = false := by
  cases coveredTransaction <;> cases superiorWrittenPermission <;> cases specialGoodsOrAboveLimit <;> cases holySeePermission <;> cases diocesanRightOr615 <;> cases localOrdinaryWrittenConsent <;> decide

/-- [p1] Define extraordinary acts and validity conditions. -/
def extraordinaryAdministrationNormCompetence (properLaw : Bool) (withinUniversalLaw : Bool) : Bool :=
  (properLaw && withinUniversalLaw)

/-- Sufficient local test: fixing withinUniversalLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryAdministrationNormCompetence_blocked (properLaw : Bool) :
    extraordinaryAdministrationNormCompetence properLaw false = false := by
  cases properLaw <;> decide

/-- [p2] Ordinary transactions under role scope; not extraordinary alienation. -/
def ordinaryExpenseValidityGate (superiorOrDesignatedOfficial : Bool) (withinFunction : Bool) (ordinaryAdministration : Bool) : Bool :=
  (superiorOrDesignatedOfficial && withinFunction && ordinaryAdministration)

/-- Sufficient local test: fixing ordinaryAdministration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryExpenseValidityGate_blocked (superiorOrDesignatedOfficial : Bool) (withinFunction : Bool) :
    ordinaryExpenseValidityGate superiorOrDesignatedOfficial withinFunction false = false := by
  cases superiorOrDesignatedOfficial <;> cases withinFunction <;> decide

/-- [p4] Additional written consent for specified institute or autonomous monastery. -/
def localOrdinaryWrittenConsentDuty (coveredAlienation : Bool) (diocesanRightOr615 : Bool) : Bool :=
  (coveredAlienation && diocesanRightOr615)

/-- Sufficient local test: fixing diocesanRightOr615 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinaryWrittenConsentDuty_blocked (coveredAlienation : Bool) :
    localOrdinaryWrittenConsentDuty coveredAlienation false = false := by
  cases coveredAlienation <;> decide

end CanonLaw.BookII.Canon638
