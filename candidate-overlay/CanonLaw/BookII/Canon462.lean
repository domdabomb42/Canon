import Std

namespace CanonLaw.BookII.Canon462

/- Canon 462: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: temporary governor excluded. -/
def convocationCompetence (diocesanBishop : Bool) (temporarilyPresiding : Bool) : Bool :=
  (diocesanBishop && (!temporarilyPresiding))

/-- Sufficient local test: fixing temporarilyPresiding = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem convocationCompetence_blocked (diocesanBishop : Bool) :
    convocationCompetence diocesanBishop true = false := by
  cases diocesanBishop <;> decide

/-- [p2] Session presiding delegation, not authority to convoke synod. -/
def synodSessionDelegationGate (diocesanBishop : Bool) (delegatedVicarGeneralOrEpiscopal : Bool) (individualSession : Bool) : Bool :=
  (diocesanBishop && delegatedVicarGeneralOrEpiscopal && individualSession)

/-- Sufficient local test: fixing individualSession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodSessionDelegationGate_blocked (diocesanBishop : Bool) (delegatedVicarGeneralOrEpiscopal : Bool) :
    synodSessionDelegationGate diocesanBishop delegatedVicarGeneralOrEpiscopal false = false := by
  cases diocesanBishop <;> cases delegatedVicarGeneralOrEpiscopal <;> decide

end CanonLaw.BookII.Canon462
