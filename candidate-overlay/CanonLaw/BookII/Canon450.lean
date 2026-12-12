import Std

namespace CanonLaw.BookII.Canon450

/- Canon 450: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: membership classification; other-rite invitees separate. -/
def membershipByLaw (withinTerritory : Bool) (diocesanOrEquivalent : Bool) (coadjutor : Bool) (auxiliary : Bool) (entrustedTitular : Bool) : Bool :=
  (withinTerritory && (diocesanOrEquivalent || coadjutor || auxiliary || entrustedTitular))

/-- Sufficient local test: fixing withinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem membershipByLaw_blocked (diocesanOrEquivalent : Bool) (coadjutor : Bool) (auxiliary : Bool) (entrustedTitular : Bool) :
    membershipByLaw false diocesanOrEquivalent coadjutor auxiliary entrustedTitular = false := by
  cases diocesanOrEquivalent <;> cases coadjutor <;> cases auxiliary <;> cases entrustedTitular <;> decide

/-- Sufficient local test: fixing withinTerritory = true, entrustedTitular = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem membershipByLaw_sufficient (diocesanOrEquivalent : Bool) (coadjutor : Bool) (auxiliary : Bool) :
    membershipByLaw true diocesanOrEquivalent coadjutor auxiliary true = true := by
  cases diocesanOrEquivalent <;> cases coadjutor <;> cases auxiliary <;> decide

/-- [p2] No membership by law, not necessarily ban on invitations. -/
def conferenceMembershipNotByLaw (otherTitularBishopOrPapalLegate : Bool) : Bool :=
  otherTitularBishopOrPapalLegate

/-- [p1] Invitation possible, consultative vote default subject to statutes. -/
def otherRiteConferenceInvitationRoute (otherRiteOrdinary : Bool) (invited : Bool) : Bool :=
  (otherRiteOrdinary && invited)

/-- Sufficient local test: fixing invited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherRiteConferenceInvitationRoute_blocked (otherRiteOrdinary : Bool) :
    otherRiteConferenceInvitationRoute otherRiteOrdinary false = false := by
  cases otherRiteOrdinary <;> decide

/-- [p1] Statutes can vary consultative default. -/
def otherRiteDeliberativeVoteRoute (otherRiteOrdinary : Bool) (invited : Bool) (statuteAllows : Bool) : Bool :=
  (otherRiteOrdinary && invited && statuteAllows)

/-- Sufficient local test: fixing statuteAllows = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherRiteDeliberativeVoteRoute_blocked (otherRiteOrdinary : Bool) (invited : Bool) :
    otherRiteDeliberativeVoteRoute otherRiteOrdinary invited false = false := by
  cases otherRiteOrdinary <;> cases invited <;> decide

end CanonLaw.BookII.Canon450
