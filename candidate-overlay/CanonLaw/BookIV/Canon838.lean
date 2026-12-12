import Std

namespace CanonLaw.BookIV.Canon838

/- Canon 838: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3 as amended 2017: conference translation publication gate, not adaptation recognition. -/
def translationPublicationGate (conferenceApproval : Bool) (romanConfirmation : Bool) : Bool :=
  (conferenceApproval && romanConfirmation)

/-- Sufficient local test: fixing romanConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem translationPublicationGate_blocked (conferenceApproval : Bool) :
    translationPublicationGate conferenceApproval false = false := by
  cases conferenceApproval <;> decide

/-- §§1–2: universal competence, separate from conference authority. -/
def apostolicLiturgicalCompetence (apostolicSee : Bool) (universalLiturgicalOrderingOrPublication : Bool) : Bool :=
  (apostolicSee && universalLiturgicalOrderingOrPublication)

/-- Sufficient local test: fixing universalLiturgicalOrderingOrPublication = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicLiturgicalCompetence_blocked (apostolicSee : Bool) :
    apostolicLiturgicalCompetence apostolicSee false = false := by
  cases apostolicSee <;> decide

/-- §2: recognitio of adaptations distinct from confirmatio of translation. -/
def adaptationRecognitionGate (conferenceApprovedAdaptation : Bool) (accordingToLaw : Bool) (apostolicRecognition : Bool) : Bool :=
  (conferenceApprovedAdaptation && accordingToLaw && apostolicRecognition)

/-- Sufficient local test: fixing apostolicRecognition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adaptationRecognitionGate_blocked (conferenceApprovedAdaptation : Bool) (accordingToLaw : Bool) :
    adaptationRecognitionGate conferenceApprovedAdaptation accordingToLaw false = false := by
  cases conferenceApprovedAdaptation <;> cases accordingToLaw <;> decide

/-- §4: binding diocesan regulations within competence. -/
def diocesanLiturgicalNormGate (diocesanBishop : Bool) (withinCompetence : Bool) (entrustedChurch : Bool) : Bool :=
  (diocesanBishop && withinCompetence && entrustedChurch)

/-- Sufficient local test: fixing entrustedChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanLiturgicalNormGate_blocked (diocesanBishop : Bool) (withinCompetence : Bool) :
    diocesanLiturgicalNormGate diocesanBishop withinCompetence false = false := by
  cases diocesanBishop <;> cases withinCompetence <;> decide

end CanonLaw.BookIV.Canon838
