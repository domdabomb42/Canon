import Std

namespace CanonLaw.BookIV.Canon889

/- Canon 889: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: only baptized unconfirmed person capable of receiving confirmation. -/
def recipientCapacity (baptized : Bool) (notConfirmed : Bool) : Bool :=
  (baptized && notConfirmed)

/-- Sufficient local test: fixing notConfirmed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recipientCapacity_blocked (baptized : Bool) :
    recipientCapacity baptized false = false := by
  cases baptized <;> decide

/-- p2: Normal instruction and disposition requirements; no inference of incapacity. -/
def reasonUsingRecipientLiceityBar (useOfReason : Bool) (deathDanger : Bool) (instructed : Bool) (disposed : Bool) (renewPromises : Bool) : Bool :=
  (useOfReason && (!deathDanger) && (!(instructed && disposed && renewPromises)))

/-- Sufficient local test: fixing deathDanger = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reasonUsingRecipientLiceityBar_blocked (useOfReason : Bool) (instructed : Bool) (disposed : Bool) (renewPromises : Bool) :
    reasonUsingRecipientLiceityBar useOfReason true instructed disposed renewPromises = false := by
  cases useOfReason <;> cases instructed <;> cases disposed <;> cases renewPromises <;> decide

/-- Sufficient local test: fixing useOfReason = true, deathDanger = false, renewPromises = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reasonUsingRecipientLiceityBar_sufficient (instructed : Bool) (disposed : Bool) :
    reasonUsingRecipientLiceityBar true false instructed disposed false = true := by
  cases instructed <;> cases disposed <;> decide

end CanonLaw.BookIV.Canon889
