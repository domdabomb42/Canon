import Std

namespace CanonLaw.BookIII.Canon823

/- Canon 823: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: competence to demand review. -/
def reviewDemandGate (competentPastor : Bool) (faithfulAuthor : Bool) (intendedPublication : Bool) (faithOrMorals : Bool) : Bool :=
  (competentPastor && faithfulAuthor && intendedPublication && faithOrMorals)

/-- Sufficient local test: fixing faithOrMorals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reviewDemandGate_blocked (competentPastor : Bool) (faithfulAuthor : Bool) (intendedPublication : Bool) :
    reviewDemandGate competentPastor faithfulAuthor intendedPublication false = false := by
  cases competentPastor <;> cases faithfulAuthor <;> cases intendedPublication <;> decide

/-- [p1] Right and duty to reject harmful writings distinct from prior review. -/
def harmfulWritingRejectionCompetence (competentPastor : Bool) (harmsFaithOrMorals : Bool) : Bool :=
  (competentPastor && harmsFaithOrMorals)

/-- Sufficient local test: fixing harmsFaithOrMorals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem harmfulWritingRejectionCompetence_blocked (competentPastor : Bool) :
    harmfulWritingRejectionCompetence competentPastor false = false := by
  cases competentPastor <;> decide

/-- [p1] Vigilance against harm to faith and morals. -/
def mediaVigilanceDuty (competentPastor : Bool) : Bool :=
  competentPastor

/-- [p2] Scope of local or collective episcopal review. -/
def bishopsMediaReviewScope (bishopOrCouncilOrConference : Bool) (entrustedFaithful : Bool) : Bool :=
  (bishopOrCouncilOrConference && entrustedFaithful)

/-- Sufficient local test: fixing entrustedFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopsMediaReviewScope_blocked (bishopOrCouncilOrConference : Bool) :
    bishopsMediaReviewScope bishopOrCouncilOrConference false = false := by
  cases bishopOrCouncilOrConference <;> decide

/-- [p2] Universal scope of review power and duty. -/
def supremeMediaReviewScope (supremeAuthority : Bool) : Bool :=
  supremeAuthority

end CanonLaw.BookIII.Canon823
