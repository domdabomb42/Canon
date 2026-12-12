import Std

namespace CanonLaw.BookIII.Canon825

/- Canon 825: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: vernacular translation publication. -/
def scriptureTranslationGate (apostolicOrConferenceApproval : Bool) (adequateAnnotations : Bool) : Bool :=
  (apostolicOrConferenceApproval && adequateAnnotations)

/-- Sufficient local test: fixing adequateAnnotations = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem scriptureTranslationGate_blocked (apostolicOrConferenceApproval : Bool) :
    scriptureTranslationGate apostolicOrConferenceApproval false = false := by
  cases apostolicOrConferenceApproval <;> decide

/-- [p1] General Scripture publication approval; vernacular translations additionally require adequate notes. -/
def scripturePublicationApprovalGate (apostolicApproval : Bool) (conferenceApproval : Bool) : Bool :=
  (apostolicApproval || conferenceApproval)

/-- Sufficient local test: fixing conferenceApproval = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem scripturePublicationApprovalGate_sufficient (apostolicApproval : Bool) :
    scripturePublicationApprovalGate apostolicApproval true = true := by
  cases apostolicApproval <;> decide

/-- [p2] Permitted collaborative preparation and publication of annotated translations, subject also to relevant approval. -/
def ecumenicalScriptureTranslationRoute (catholicFaithful : Bool) (collaborationSeparatedChristians : Bool) (conferencePermission : Bool) (appropriateAnnotations : Bool) : Bool :=
  (catholicFaithful && collaborationSeparatedChristians && conferencePermission && appropriateAnnotations)

/-- Sufficient local test: fixing appropriateAnnotations = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecumenicalScriptureTranslationRoute_blocked (catholicFaithful : Bool) (collaborationSeparatedChristians : Bool) (conferencePermission : Bool) :
    ecumenicalScriptureTranslationRoute catholicFaithful collaborationSeparatedChristians conferencePermission false = false := by
  cases catholicFaithful <;> cases collaborationSeparatedChristians <;> cases conferencePermission <;> decide

end CanonLaw.BookIII.Canon825
